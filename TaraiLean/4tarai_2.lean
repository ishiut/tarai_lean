module

/-
  This is the copy of the file you mostly created from my question.
  I would like to rework this.
  You defined almost the same measure for termination and non-termination.
  My guess is that we can use the following measure v for both cases.

  v0(a, b, c, d)= if a ≤ b then 0 else 1
  v1(a, b, c, d)= (the spread of a, b, c, d)
  v2(a, b, c, d)= if b>c>d then 1 else 0
  v3(a, b, c, d)= a+b+c+d-4*min(a, b, c, d)
  v4(a, b, c, e)= if a ≤ b then 0 else a - b
  v(a, b, c, d)=(v0, v1, v2, v3, v4)

  in the lexicographical ordering exist the shifts of (1, 0, 3, 3) as a special case.
  If it does not work, I would appreciate the counterexample.
-/

/-!
## Answer: `v` works for the loop part, not for termination

* **Non-termination (Part 3, `Step.phi`).** `v` works, with no special case: along
  every call between non-terminating inputs outside the loop it strictly decreases.
  Part 3 now uses `v` as its potential.
* **Termination (`term_of_not_nt`).** `v` does not work, and not because of a finite
  set of special cases. It decreases along every *inner* call of a terminating
  input (even for the shifts of `(1,0,3,3)`), but not along every *outer* call:
  - `t(2,1,0,0)` terminates and makes the outer call `t(1,0,0,2)`. Both have
    `v = (1, 2, 0, 3, 1)` (`v_counterexample₁`).
  - `t(3,2,0,0)` terminates and makes the outer call `t(2,0,0,3)`, and `v` goes up from
    `(1, 3, 0, 5, 1)` to `(1, 3, 0, 5, 2)` (`v_counterexample₂`).

  These belong to infinite families, e.g. `(k,k-1,0,0) ⟶ (k-1,0,0,k)` for every `k ≥ 2`.
* **No single measure of this shape works.** Replacing `v2` by any function of the
  class (`b ≤ c`; `c < b, c ≤ d`; `d < c < b`) does not help: a computer check of all
  27 choices found none that works for both parts. The class itself (the old `ν`)
  works for termination, with the `(1,0,3,3)` exception, but fails in the loop part.
  For example `(1,0,4,4) ⟶ (3,1,0,4)` stays in the spread `4` and raises the class
  from 1 to 2 (`cls_not_potential`). So the termination proof keeps `ν`, and the loop
  part uses `v`.
* **A wider search also failed.** On same-spread calls the two proofs pull in opposite
  directions: `(3,1,0,2) ⟶ (2,0,2,3)` (termination) lowers the class but raises
  `sum − 4·min`, while `(1,0,4,4) ⟶ (3,1,0,4)` (loop) does the opposite. A computer
  search over lexicographic tuples (up to six components) built from the spread, the
  class and its variants, `[b > c > d]`, `a − b`, indicators of the minimum and maximum
  position, and all linear combinations `Σ kᵢ (xᵢ − min)` with `|kᵢ| ≤ 2`, found no
  measure that works for both. After the spread, only `[b > c > d]` and `[a = max]`
  never increase on such calls.
* **So the two measures are now written the same way**, as tuples of the same functions
  of `x : Q`, differing only in the third component (see "The two measures" below).

# The four dimensional tarai function

## Closed form

Under lazy evaluation the value of `t` is (`F` below)

  t(a, b, c, d) = b   if a ≤ b
                = c   if b < a and b ≤ c
                = d   if c < b < a and c ≤ d
                = a   if d < c < b < a

## Call-by-value: a non-terminating input

`t(1, 0, 4, 3)` does not terminate under call-by-value. Its first three inner
calls are base cases: `t(0,0,4,3) = 0`, `t(-1,4,3,1) = 4`, `t(3,3,1,0) = 3`.
The fourth one is `t(2, 1, 0, 4)`, whose inner calls are
`t(1,1,0,4) = 1`, `t(0,0,4,2) = 0`, `t(-1,4,2,1) = 4`, `t(3,2,1,0) = 3`
(all of them terminate). So its outer call is `t(1, 0, 4, 3)` again:

  t(1,0,4,3) ⟶ t(2,1,0,4) ⟶ t(1,0,4,3) ⟶ ⋯

A brute-force search shows that it is a smallest example: no input with
entries in `{0,1,2,3}` loops. Under lazy evaluation there is no loop:
`t(1,0,4,3) = t(0, 4, _, _) = 4`, and the call `t(2,1,0,4)` is never made.

We model call-by-value as an inductive big-step relation `CBV`. The language
is deterministic and never gets stuck, so "no derivation" means exactly
"the evaluation runs forever". `cbv_diverges` proves that `t(1,0,4,3)` has
no derivation.

## Call-by-value: this is the only loop (Part 3)

Termination is unchanged by adding a constant to all four arguments ("shifts").
Part 3 shows that, up to shifts, `t(1,0,4,3) ⟶ t(2,1,0,4) ⟶ t(1,0,4,3)` is the
*only* loop: every non-terminating call-by-value evaluation ends up in it.

1. **Exact termination criterion** (`term_iff`). For `b < a`, call-by-value
   diverges iff `NT a b c d` holds. `NT` has one case per class:
   * `b ≤ c`, `b ≤ d` (min `m = b`): `c ≥ m+4`, `d ≥ m+2`, `c + d ≥ 2m+7`;
   * `b ≤ c`, `d < b` (min `m = d`): `a ≥ m+4`, `b ≥ m+2`, `a + b ≥ 2m+7`;
   * `c < b`, `c ≤ d` (min `m = c`): `d ≥ m+4`;
   * `d < c < b < a`: `a ≥ d+4`.

   *`NT` diverges* (`not_nt_of_cbv`): every `NT` input has an `NT` inner call
   (`nt_inner`; one rule per class), except the shifts of `(2,1,0,4)` and
   `(4,2,1,0)`. Their inner calls terminate, and their outer calls,
   `(1,0,4,3)` and `(3,1,0,4)`, are `NT`.
   *Everything else terminates* (`term_of_not_nt`): no call leaves the
   complement of `NT`, and the measure `ν = (v0, v1, cls, v3, v4)` =
   ([a > b], spread, class, sum − 4·min, a − b) decreases lexicographically. The one exception is the fourth inner call of
   a shift of `(1,0,3,3)`, which is handled by unfolding it one step.

2. **Call graph** (`Step`). `t(x)` calls its four inner calls and, only if all
   of them terminate, its outer call. If `t(x)` terminates, there is no infinite
   chain of calls below it (`acc_of_cbv`), so every input on a loop diverges.

3. **Potential** (`Step.phi`). On non-terminating calls outside the known loop,
   the measure `v = (v0, v1, v2, v3, v4)` proposed at the top of the file strictly
   decreases lexicographically along every call. It differs from `ν` only in the
   third component, `v2 = [b > c > d]` instead of the class. (On these inputs `v0 = 1`, and only
   `(spread, [b > c > d], sum − 4·min)` matters.) The four inner calls are rotations
   with one entry lowered by 1, so the spread cannot grow. If it stays the same,
   the minimum stays the same and the sum drops by 1, and a rotation never
   enters class `d < c < b < a` with the same spread. The outer call is made
   only if all four inner calls terminate. By `nt_inner`, this forces a shift
   of `(2,1,0,4)` (the known loop) or of `(4,2,1,0)`, whose outer call
   `(3,1,0,4)` leaves class 3.

4. From the loop, every non-terminating call stays in the loop (`Step.bad`).
   So a loop through any other input would make the potential strictly
   decrease all the way around, which is impossible (`only_loop`). The loop
   itself exists (`loop_exists`).

## Call-by-need: termination for every input

Expressions are `Expr` (integer literals, `e - 1`, and calls of `t`), and
`Lazy e v` is lazy big-step evaluation. A call `t(e₁,e₂,e₃,e₄)` forces `e₁`
and `e₂` to values `a`, `b` (the test `a ≤ b` needs them). If `a > b` it
continues with the body, where `x` and `y` are replaced by their values
(the sharing given by call-by-need). `z` and `w` stay unevaluated thunks
`e₃`, `e₄`, which are copied into the four new thunks. Call-by-need and
call-by-name terminate on the same programs (sharing only saves work), so
copying the thunks instead of sharing them does not affect termination.

The main lemma `key` says: if `e₁ ⇓ a`, `e₂ ⇓ b`, and `e₃ ⇓ c`, `e₄ ⇓ d`
*whenever the closed form would look at them* (`c` is needed iff `b < a`,
`d` iff also `c < b`), then `t(e₁,e₂,e₃,e₄) ⇓ F a b c d`. It is proved by
well-founded induction on the measure

  μ(a,b,c,d) = (0, 0)              if a ≤ b
             = (k, a - b)          otherwise, where
               k = 1 if b ≤ c,  k = 2 if c < b, c ≤ d,  k = 3 if d < c < b,

which is the length of the strictly decreasing run `a > b > c > d`. With
`p, q, r, s` the closed-form values of the four inner calls:

* `t(a-1,b,c,d)`: `k` stays the same and `a - b` drops (or the call is a base case);
* `t(b-1,c,d,a)`: `k` drops;
* `t(c-1,d,a,b)`: it is forced only if `p > q`. That forces `c < b`, and it is
  then either a base case or has `k = 1 < 3`;
* `t(d-1,a,b,c)`: it is forced only if `p > q > r`, and then it is always a base case;
* the outer call `t(p,q,r,s)`: either a base case or `k` drops.

The call-by-value loop goes through `t(d-1,a,b,c)`. Lazy evaluation reaches
that call only when it is a base case, which is why the lazy version terminates.

`lazy_total` then shows by structural induction that *every* expression
evaluates, to its closed-form value `den e`. In particular
`t(a, b, c, d) ⇓ F a b c d` for all integers (`lazy_terminates`).
-/

namespace GTarai

/-! ### Closed form -/

/-- Closed form of the four dimensional tarai function. -/
def F (a b c d : Int) : Int :=
  if a ≤ b then b else if b ≤ c then c else if c ≤ d then d else a

theorem F_spec (a b c d : Int) :
    (a ≤ b ∧ F a b c d = b) ∨ (b < a ∧ b ≤ c ∧ F a b c d = c) ∨
    (b < a ∧ c < b ∧ c ≤ d ∧ F a b c d = d) ∨
    (b < a ∧ c < b ∧ d < c ∧ F a b c d = a) := by
  unfold F
  repeat' split
  all_goals omega

/-- `F` satisfies the defining recursive equation of the tarai function. -/
theorem F_rec {a b c d : Int} (h : b < a) :
    F a b c d = F (F (a-1) b c d) (F (b-1) c d a) (F (c-1) d a b) (F (d-1) a b c) := by
  have h0 := F_spec a b c d
  have h1 := F_spec (a-1) b c d
  have h2 := F_spec (b-1) c d a
  have h3 := F_spec (c-1) d a b
  have h4 := F_spec (d-1) a b c
  have h5 := F_spec (F (a-1) b c d) (F (b-1) c d a) (F (c-1) d a b) (F (d-1) a b c)
  omega

/-! ### Call-by-value diverges on `t(1, 0, 4, 3)` -/

/-- Call-by-value big-step evaluation: `CBV a b c d v` means that evaluating
`t(a, b, c, d)` eagerly terminates with value `v`. All four inner calls are
evaluated before the outer call. -/
inductive CBV : Int → Int → Int → Int → Int → Prop
  | base {a b c d : Int} : a ≤ b → CBV a b c d b
  | step {a b c d p q r s v : Int} : b < a →
      CBV (a-1) b c d p → CBV (b-1) c d a q → CBV (c-1) d a b r → CBV (d-1) a b c s →
      CBV p q r s v → CBV a b c d v

/-- Whenever call-by-value terminates, it computes the closed form. -/
theorem CBV.sound {a b c d v : Int} (h : CBV a b c d v) : v = F a b c d := by
  induction h with
  | base h => unfold F; simp [h]
  | step hlt _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    subst ih1 ih2 ih3 ih4; rw [ih5, F_rec hlt]

theorem cbv_loop_aux {a b c d v : Int} (h : CBV a b c d v) :
    ¬ (a = 1 ∧ b = 0 ∧ c = 4 ∧ d = 3) ∧ ¬ (a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 4) := by
  induction h with
  | base h => omega
  | @step a b c d p q r s v _ h1 h2 h3 h4 _ _ _ _ ih4 ih5 =>
    -- `t(1,0,4,3)` needs `t(2,1,0,4)`; `t(2,1,0,4)` calls `t(1,0,4,3)` as its outer call.
    have e1 := h1.sound; have e2 := h2.sound; have e3 := h3.sound; have e4 := h4.sound
    refine ⟨fun ⟨ha, hb, hc, hd⟩ => ?_, fun ⟨ha, hb, hc, hd⟩ => ?_⟩
    · subst ha hb hc hd; exact ih4.2 (by decide)
    · subst ha hb hc hd
      simp only [F] at e1 e2 e3 e4
      simp at e1 e2 e3 e4
      exact ih5.1 (by omega)

/-- **Call-by-value does not terminate on `t(1, 0, 4, 3)`.** -/
theorem cbv_diverges : ¬ ∃ v, CBV 1 0 4 3 v := by
  rintro ⟨v, h⟩
  exact (cbv_loop_aux h).1 ⟨rfl, rfl, rfl, rfl⟩

/-! ### Call-by-need terminates on every input -/

/-- Expressions: integer literals, predecessor, and calls of `t`. -/
inductive Expr
  | num : Int → Expr
  | pred : Expr → Expr
  | t : Expr → Expr → Expr → Expr → Expr

open Expr

/-- Lazy big-step evaluation. A call forces only its first two arguments; the
last two are passed on unevaluated (as thunks) to the body. -/
inductive Lazy : Expr → Int → Prop
  | num (n : Int) : Lazy (num n) n
  | pred {e : Expr} {v : Int} : Lazy e v → Lazy (pred e) (v - 1)
  | base {e₁ e₂ e₃ e₄ : Expr} {a b : Int} :
      Lazy e₁ a → Lazy e₂ b → a ≤ b → Lazy (t e₁ e₂ e₃ e₄) b
  | step {e₁ e₂ e₃ e₄ : Expr} {a b v : Int} :
      Lazy e₁ a → Lazy e₂ b → b < a →
      Lazy (t (t (num (a-1)) (num b) e₃ e₄)
              (t (num (b-1)) e₃ e₄ (num a))
              (t (pred e₃) e₄ (num a) (num b))
              (t (pred e₄) (num a) (num b) e₃)) v →
      Lazy (t e₁ e₂ e₃ e₄) v

/-- Termination measure (see the module docstring). -/
def μ (a b c d : Int) : Nat × Nat :=
  if a ≤ b then (0, 0)
  else (if b ≤ c then 1 else if c ≤ d then 2 else 3, (a - b).toNat)

theorem lex {x y : Nat × Nat} (h : x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)) :
    Prod.Lex (· < ·) (· < ·) x y := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  rw [Prod.lex_def]; exact h

/-- If the outer call is not a base case, then `c < b`. -/
theorem cb_of_pq {a b c d : Int} (_h : b < a) (hpq : F (b-1) c d a < F (a-1) b c d) :
    c < b := by
  have h1 := F_spec (a-1) b c d
  have h2 := F_spec (b-1) c d a
  omega

/-- The main lemma; see the module docstring. -/
theorem key (a b c d : Int) (e₁ e₂ e₃ e₄ : Expr)
    (h₁ : Lazy e₁ a) (h₂ : Lazy e₂ b)
    (h₃ : b < a → Lazy e₃ c) (h₄ : b < a → c < b → Lazy e₄ d) :
    Lazy (t e₁ e₂ e₃ e₄) (F a b c d) := by
  by_cases hab : a ≤ b
  · have : F a b c d = b := by unfold F; simp [hab]
    rw [this]; exact Lazy.base h₁ h₂ hab
  · have hlt : b < a := by omega
    refine Lazy.step h₁ h₂ hlt ?_
    have hP : Lazy (t (num (a-1)) (num b) e₃ e₄) (F (a-1) b c d) :=
      key (a-1) b c d _ _ _ _ (Lazy.num _) (Lazy.num _)
        (fun _ => h₃ hlt) (fun _ hcb => h₄ hlt hcb)
    have hQ : Lazy (t (num (b-1)) e₃ e₄ (num a)) (F (b-1) c d a) :=
      key (b-1) c d a _ _ _ _ (Lazy.num _) (h₃ hlt)
        (fun hcb => h₄ hlt (by omega)) (fun _ _ => Lazy.num _)
    rw [F_rec hlt]
    exact key _ _ _ _ _ _ _ _ hP hQ
      (fun hpq => key (c-1) d a b _ _ _ _ (Lazy.pred (h₃ hlt))
        (h₄ hlt (cb_of_pq hlt hpq)) (fun _ => Lazy.num _) (fun _ _ => Lazy.num _))
      (fun hpq _ => key (d-1) a b c _ _ _ _ (Lazy.pred (h₄ hlt (cb_of_pq hlt hpq)))
        (Lazy.num _) (fun _ => Lazy.num _) (fun _ _ => h₃ hlt))
termination_by μ a b c d
decreasing_by
  all_goals
    apply lex
    try have := cb_of_pq hlt ‹_›
    first
      | (unfold μ; repeat' split) <;> omega
      | (have h1 := F_spec (a-1) b c d
         have h2 := F_spec (b-1) c d a
         have h3 := F_spec (c-1) d a b
         have h4 := F_spec (d-1) a b c
         generalize F (a-1) b c d = p at *
         generalize F (b-1) c d a = q at *
         generalize F (c-1) d a b = r at *
         generalize F (d-1) a b c = s at *
         (unfold μ; repeat' split) <;> omega)

/-- Denotation of an expression, via the closed form. -/
def den : Expr → Int
  | num n => n
  | pred e => den e - 1
  | t e₁ e₂ e₃ e₄ => F (den e₁) (den e₂) (den e₃) (den e₄)

/-- **Every expression terminates under lazy evaluation**, with value `den e`. -/
theorem lazy_total : ∀ e : Expr, Lazy e (den e)
  | num n => Lazy.num n
  | pred e => Lazy.pred (lazy_total e)
  | t e₁ e₂ e₃ e₄ =>
    key _ _ _ _ _ _ _ _ (lazy_total e₁) (lazy_total e₂)
      (fun _ => lazy_total e₃) (fun _ _ => lazy_total e₄)

/-- **With call-by-need, `t(a, b, c, d)` terminates for all integers**, and its
value is given by the closed form `F`. -/
theorem lazy_terminates (a b c d : Int) :
    Lazy (t (num a) (num b) (num c) (num d)) (F a b c d) :=
  lazy_total (t (num a) (num b) (num c) (num d))

/-- Lazy evaluation is deterministic, so `F a b c d` is *the* value. -/
theorem Lazy.det {e : Expr} {v w : Int} (h : Lazy e v) (h' : Lazy e w) : v = w := by
  induction h generalizing w with
  | num n => cases h'; rfl
  | pred _ ih => cases h' with | pred h' => rw [ih h']
  | base _ _ hab ih₁ ih₂ =>
    cases h' with
    | base _ h₂ _ => exact ih₂ h₂
    | step h₁ h₂ hlt _ => have := ih₁ h₁; have := ih₂ h₂; omega
  | step _ _ hlt _ ih₁ ih₂ ih =>
    cases h' with
    | base h₁ h₂ hab => have := ih₁ h₁; have := ih₂ h₂; omega
    | step h₁ h₂ _ h =>
      have e1 := ih₁ h₁; have e2 := ih₂ h₂; subst e1 e2; exact ih h


/-! ### Part 3: the call-by-value loop is unique -/

/-- `t(a, b, c, d)` terminates under call-by-value. -/
def Term (a b c d : Int) : Prop := ∃ v, CBV a b c d v

/-- The exact set of inputs on which call-by-value does not terminate
(`term_iff`). -/
def NT (a b c d : Int) : Prop :=
  b < a ∧ ((b ≤ c ∧ b + 4 ≤ c ∧ b + 2 ≤ d ∧ 2 * b + 7 ≤ c + d) ∨
           (b ≤ c ∧ d < b ∧ d + 4 ≤ a ∧ d + 2 ≤ b ∧ 2 * d + 7 ≤ a + b) ∨
           (c < b ∧ c ≤ d ∧ c + 4 ≤ d) ∨
           (c < b ∧ d < c ∧ d + 4 ≤ a))

/-! #### `NT` inputs do not terminate -/

/-- Every `NT` input has an `NT` inner call, except the shifts of
`(2,1,0,4)` and `(4,2,1,0)`. -/
theorem nt_inner {a b c d : Int} (h : NT a b c d) :
    NT (a-1) b c d ∨ NT (b-1) c d a ∨ NT (c-1) d a b ∨ NT (d-1) a b c ∨
    (b = a - 1 ∧ c = a - 2 ∧ d = a + 2) ∨ (b = a - 2 ∧ c = a - 3 ∧ d = a - 4) := by
  obtain ⟨hab, H | H | H | H⟩ := h
  · by_cases ha : b + 2 ≤ a
    · left; unfold NT; omega
    by_cases hc : d + 1 < c
    · right; right; left; unfold NT; omega
    · right; right; right; left; unfold NT; omega
  · right; right; left; unfold NT; omega
  · by_cases ha : b + 2 ≤ a
    · left; unfold NT; omega
    by_cases hb : c + 2 ≤ b
    · right; left; unfold NT; omega
    by_cases hd : c + 5 ≤ d
    · right; right; right; left; unfold NT; omega
    · right; right; right; right; left; omega
  · by_cases hb : c + 2 ≤ b
    · right; left; unfold NT; omega
    by_cases hc : d + 2 ≤ c
    · right; right; left; unfold NT; omega
    by_cases ha : d + 5 ≤ a
    · left; unfold NT; omega
    · right; right; right; right; right; omega

/-- The outer call of a shift of `(2,1,0,4)` is a shift of `(1,0,4,3)`. -/
theorem outer_2104 {a b c d : Int} (h : b = a - 1 ∧ c = a - 2 ∧ d = a + 2) :
    F (a-1) b c d = a - 1 ∧ F (b-1) c d a = a - 2 ∧ F (c-1) d a b = a + 2 ∧
    F (d-1) a b c = a + 1 := by
  have h1 := F_spec (a-1) b c d
  have h2 := F_spec (b-1) c d a
  have h3 := F_spec (c-1) d a b
  have h4 := F_spec (d-1) a b c
  omega

/-- The outer call of a shift of `(4,2,1,0)` is a shift of `(3,1,0,4)`. -/
theorem outer_4210 {a b c d : Int} (h : b = a - 2 ∧ c = a - 3 ∧ d = a - 4) :
    F (a-1) b c d = a - 1 ∧ F (b-1) c d a = a - 3 ∧ F (c-1) d a b = a - 4 ∧
    F (d-1) a b c = a := by
  have h1 := F_spec (a-1) b c d
  have h2 := F_spec (b-1) c d a
  have h3 := F_spec (c-1) d a b
  have h4 := F_spec (d-1) a b c
  omega

/-- **`NT` inputs do not terminate under call-by-value.** -/
theorem not_nt_of_cbv {a b c d v : Int} (h : CBV a b c d v) : ¬ NT a b c d := by
  induction h with
  | base h => unfold NT; omega
  | step hlt h1 h2 h3 h4 _ ih1 ih2 ih3 ih4 ih5 =>
    intro hN
    rw [h1.sound, h2.sound, h3.sound, h4.sound] at ih5
    rcases nt_inner hN with h | h | h | h | h | h
    · exact ih1 h
    · exact ih2 h
    · exact ih3 h
    · exact ih4 h
    · obtain ⟨e1, e2, e3, e4⟩ := outer_2104 h
      rw [e1, e2, e3, e4] at ih5; exact ih5 (by unfold NT; omega)
    · obtain ⟨e1, e2, e3, e4⟩ := outer_4210 h
      rw [e1, e2, e3, e4] at ih5; exact ih5 (by unfold NT; omega)

/-! #### All other inputs terminate -/

theorem nt_of_nt1 {a b c d : Int} (h : NT (a-1) b c d) : NT a b c d := by
  unfold NT at *; omega
theorem nt_of_nt2 {a b c d : Int} (hlt : b < a) (h : NT (b-1) c d a) : NT a b c d := by
  unfold NT at *; omega
theorem nt_of_nt3 {a b c d : Int} (hlt : b < a) (h : NT (c-1) d a b) : NT a b c d := by
  unfold NT at *; omega
theorem nt_of_nt4 {a b c d : Int} (hlt : b < a) (h : NT (d-1) a b c) : NT a b c d := by
  unfold NT at *; omega

theorem nt_of_nt5 {a b c d : Int} (hlt : b < a)
    (h : NT (F (a-1) b c d) (F (b-1) c d a) (F (c-1) d a b) (F (d-1) a b c)) : NT a b c d := by
  have h1 := F_spec (a-1) b c d
  have h2 := F_spec (b-1) c d a
  have h3 := F_spec (c-1) d a b
  have h4 := F_spec (d-1) a b c
  generalize F (a-1) b c d = p at *
  generalize F (b-1) c d a = q at *
  generalize F (c-1) d a b = r at *
  generalize F (d-1) a b c = s at *
  unfold NT at *
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega

/-! #### The two measures

Both measures are lexicographic tuples of functions of `x = (a, b, c, d) : Q`, and they
share every component except the third:

  ν x = (v0, v1, cls, v3, v4)     for termination (`term_of_not_nt`),
  v x = (v0, v1, v2,  v3, v4)     for the loop (`Step.phi`; proposed at the top of the file),

with `v0 = [a > b]`, `v1` the spread, `v3 = sum − 4·min`, `v4 = a − b` (`0` for a base case),
and for the third component, by the class of `x` (`b ≤ c`; `c < b, c ≤ d`; `d < c < b`):

  cls = 1, 2, 3,      v2 = [b > c > d] = 0, 0, 1.

Neither can replace the other (`v_counterexample₁`, `v_counterexample₂`,
`cls_not_potential` at the end of the file), and a computer search for a single measure
of this kind found none. -/

abbrev Q := Int × Int × Int × Int

def v0 (x : Q) : Int := if x.1 ≤ x.2.1 then 0 else 1
def v1 (x : Q) : Int :=
  max (max x.1 x.2.1) (max x.2.2.1 x.2.2.2) - min (min x.1 x.2.1) (min x.2.2.1 x.2.2.2)
def cls (x : Q) : Int := if x.2.1 ≤ x.2.2.1 then 1 else if x.2.2.1 ≤ x.2.2.2 then 2 else 3
def v2 (x : Q) : Int := if x.2.1 ≤ x.2.2.1 then 0 else if x.2.2.1 ≤ x.2.2.2 then 0 else 1
def v3 (x : Q) : Int :=
  x.1 + x.2.1 + x.2.2.1 + x.2.2.2 - 4 * min (min x.1 x.2.1) (min x.2.2.1 x.2.2.2)
def v4 (x : Q) : Int := if x.1 ≤ x.2.1 then 0 else x.1 - x.2.1

/-- `ν y < ν x` in the lexicographic order. -/
def NuLt (y x : Q) : Prop :=
  v0 y < v0 x ∨ (v0 y = v0 x ∧ (v1 y < v1 x ∨ (v1 y = v1 x ∧ (cls y < cls x ∨ (cls y = cls x ∧
    (v3 y < v3 x ∨ (v3 y = v3 x ∧ v4 y < v4 x)))))))

/-- `v y < v x` in the lexicographic order. -/
def VLt (y x : Q) : Prop :=
  v0 y < v0 x ∨ (v0 y = v0 x ∧ (v1 y < v1 x ∨ (v1 y = v1 x ∧ (v2 y < v2 x ∨ (v2 y = v2 x ∧
    (v3 y < v3 x ∨ (v3 y = v3 x ∧ v4 y < v4 x)))))))

/-- `v y ≤ v x` in the lexicographic order. -/
def VLe (y x : Q) : Prop :=
  VLt y x ∨ (v0 y = v0 x ∧ v1 y = v1 x ∧ v2 y = v2 x ∧ v3 y = v3 x ∧ v4 y = v4 x)

/-! #### All other inputs terminate: the measure `ν` -/

/-- `ν` as a tuple of natural numbers (all components are nonnegative), for
`termination_by`. -/
def ν (x : Q) : Nat × Nat × Nat × Nat × Nat :=
  ((v0 x).toNat, (v1 x).toNat, (cls x).toNat, (v3 x).toNat, (v4 x).toNat)

theorem nonneg (x : Q) : 0 ≤ v0 x ∧ 0 ≤ v1 x ∧ 0 ≤ cls x ∧ 0 ≤ v3 x ∧ 0 ≤ v4 x := by
  unfold v0 v1 cls v3 v4; repeat' split
  all_goals omega

theorem nu_lex {y x : Q} (h : NuLt y x) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))
      (ν y) (ν x) := by
  have := nonneg y; have := nonneg x
  unfold ν; simp only [Prod.lex_def]; unfold NuLt at h
  omega

theorem dec1 {a b c d : Int} (hlt : b < a) : NuLt (a-1, b, c, d) (a, b, c, d) := by
  unfold NuLt v0 v1 cls v3 v4; dsimp only; repeat' split
  all_goals omega
theorem dec2 {a b c d : Int} (hlt : b < a) : NuLt (b-1, c, d, a) (a, b, c, d) := by
  unfold NuLt v0 v1 cls v3 v4; dsimp only; repeat' split
  all_goals omega
theorem dec3 {a b c d : Int} (hlt : b < a) : NuLt (c-1, d, a, b) (a, b, c, d) := by
  unfold NuLt v0 v1 cls v3 v4; dsimp only; repeat' split
  all_goals omega
theorem dec4 {a b c d : Int} (hlt : b < a) (hn : ¬ NT a b c d)
    (hs : ¬ (b = a - 1 ∧ c = a + 2 ∧ d = a + 2)) : NuLt (d-1, a, b, c) (a, b, c, d) := by
  unfold NT at hn
  unfold NuLt v0 v1 cls v3 v4; dsimp only; repeat' split
  all_goals omega
set_option maxHeartbeats 4000000 in
theorem dec5 {a b c d : Int} (hlt : b < a) :
    NuLt (F (a-1) b c d, F (b-1) c d a, F (c-1) d a b, F (d-1) a b c) (a, b, c, d) := by
  have h1 := F_spec (a-1) b c d
  have h2 := F_spec (b-1) c d a
  have h3 := F_spec (c-1) d a b
  have h4 := F_spec (d-1) a b c
  generalize F (a-1) b c d = p at *
  generalize F (b-1) c d a = q at *
  generalize F (c-1) d a b = r at *
  generalize F (d-1) a b c = s at *
  unfold NuLt v0 v1 cls v3 v4; dsimp only
  by_cases hpq : p ≤ q
  · left; repeat' split
    all_goals omega
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    (try omega) <;> rcases h3 with h3 | h3 | h3 | h3 <;> (try omega) <;>
    rcases h4 with h4 | h4 | h4 | h4 <;> (try omega) <;>
    (repeat' split) <;> omega

/-- **Every input outside `NT` terminates under call-by-value.** -/
theorem term_of_not_nt (a b c d : Int) (hn : ¬ NT a b c d) : Term a b c d := by
  by_cases hab : a ≤ b
  · exact ⟨b, CBV.base hab⟩
  have hlt : b < a := by omega
  have d1 := dec1 (c := c) (d := d) hlt
  have d2 := dec2 (c := c) (d := d) hlt
  have d3 := dec3 (c := c) (d := d) hlt
  have d5 := dec5 (c := c) (d := d) hlt
  obtain ⟨p, hp⟩ := term_of_not_nt (a-1) b c d (fun h => hn (nt_of_nt1 h))
  obtain ⟨q, hq⟩ := term_of_not_nt (b-1) c d a (fun h => hn (nt_of_nt2 hlt h))
  obtain ⟨r, hr⟩ := term_of_not_nt (c-1) d a b (fun h => hn (nt_of_nt3 hlt h))
  have hs : Term (d-1) a b c := by
    by_cases hsp : b = a - 1 ∧ c = a + 2 ∧ d = a + 2
    · -- the shifts of `(1,0,3,3)`: the fourth inner call is a shift of `(2,1,0,3)`,
      -- whose only non-base call is its outer call, a shift of `(1,0,3,2)`.
      have d6 : NuLt (a, a-1, a+2, a+1) (a, b, c, d) := by
        unfold NuLt v0 v1 cls v3 v4; dsimp only; repeat' split
        all_goals omega
      obtain ⟨w, hw⟩ := term_of_not_nt a (a-1) (a+2) (a+1) (by unfold NT; omega)
      obtain ⟨hb, hc, hd⟩ := hsp
      subst hb hc hd
      refine ⟨w, CBV.step (by omega) (CBV.base (by omega)) (CBV.base (by omega))
        (CBV.base (by omega)) (CBV.base (by omega)) ?_⟩
      rw [show a + 2 - 1 = a + 1 by omega]
      exact hw
    · have d4 := dec4 hlt hn hsp
      exact term_of_not_nt (d-1) a b c (fun h => hn (nt_of_nt4 hlt h))
  obtain ⟨s, hs⟩ := hs
  have ep := hp.sound; have eq := hq.sound; have er := hr.sound; have es := hs.sound
  subst ep eq er es
  obtain ⟨v, hv⟩ := term_of_not_nt (F (a-1) b c d) (F (b-1) c d a) (F (c-1) d a b)
    (F (d-1) a b c) (fun h => hn (nt_of_nt5 hlt h))
  exact ⟨v, CBV.step hlt hp hq hr hs hv⟩
termination_by ν (a, b, c, d)
decreasing_by all_goals (apply nu_lex; assumption)

/-- **Exact termination criterion for call-by-value.** -/
theorem term_iff (a b c d : Int) : Term a b c d ↔ ¬ NT a b c d :=
  ⟨fun ⟨_, h⟩ => not_nt_of_cbv h, term_of_not_nt a b c d⟩

/-! #### Two other views of `NT`

**An alternative form** (`NT_iff`). `NT` says: `a > b`; the entry after the minimum of
`b, c, d`, read cyclically through `b → c → d → a`, is at least the minimum plus `4`;
and, only when `b ≤ c`, the other entry next to the minimum (`d` after `b`, or `b`
after `d`) is at least the minimum plus `2`, except for the two inputs where both
bounds hold with equality. When two of `b, c, d` tie for the minimum, both bounds are
required, and they are contradictory, so ties are never in `NT`.

**Upward closure** (`div_mono₁` … `div_mono₄`). In each case of `NT` (by class and
position of the minimum), raising the arguments other than the minimum, while staying
in the case, keeps an input divergent. This is what suggested the form of `NT`, as
"at least one of finitely many minimal elements": `(1,0,4,3)`, `(1,0,5,2)`;
`(4,3,3,0)`, `(5,2,2,0)`; `(2,1,0,4)`; `(4,2,1,0)` (up to shifts). The proofs go through
`term_iff`. A direct proof would need an argument special to `n = 4`: for `n = 5` the
property fails within a single class (`t(3,1,0,5,0)` diverges, `t(3,2,0,5,0)`
terminates). Staying in the case matters: see `leave_case`. -/

/-- The alternative form of `NT`. -/
def NT' (a b c d : Int) : Prop :=
  b < a ∧
  ((b = min b (min c d) → b + 4 ≤ c) ∧ (c = min b (min c d) → c + 4 ≤ d) ∧
   (d = min b (min c d) → d + 4 ≤ a)) ∧
  (b ≤ c → b + 2 ≤ d ∨ d + 2 ≤ b) ∧
  (b ≤ c → ¬ ((b + 4 = c ∧ b + 2 = d) ∨ (d + 4 = a ∧ d + 2 = b)))

theorem NT_iff (a b c d : Int) : NT a b c d ↔ NT' a b c d := by
  unfold NT NT'; omega

/-- Upward closure, case `b ≤ c`, `b ≤ d` (the minimum is `b`): raising `a`, `c`, `d`
keeps an input divergent. -/
theorem div_mono₁ {a b c d a' c' d' : Int} (hx : ¬ Term a b c d)
    (h1 : b ≤ c) (h2 : b ≤ d) (ha : a ≤ a') (hc : c ≤ c') (hd : d ≤ d') :
    ¬ Term a' b c' d' := by
  rw [term_iff] at *; unfold NT at *; omega

/-- Case `b ≤ c`, `d < b` (the minimum is `d`): raising `a`, `b`, `c`, while keeping
`b ≤ c`, keeps an input divergent. -/
theorem div_mono₂ {a b c d a' b' c' : Int} (hx : ¬ Term a b c d)
    (h1 : b ≤ c) (h2 : d < b) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (h1' : b' ≤ c')
    (h0 : b' < a') : ¬ Term a' b' c' d := by
  rw [term_iff] at *; unfold NT at *; omega

/-- Case `c < b`, `c ≤ d` (the minimum is `c`): raising `d` keeps an input divergent,
and `a`, `b` may be changed freely as long as `c < b < a`. (Here `NT` depends only on
`d - c`.) -/
theorem div_mono₃ {a b c d a' b' d' : Int} (hx : ¬ Term a b c d)
    (h1 : c < b) (h2 : c ≤ d) (hd : d ≤ d') (h1' : c < b') (h0 : b' < a') :
    ¬ Term a' b' c d' := by
  rw [term_iff] at *; unfold NT at *; omega

/-- Case `d < c < b < a` (the minimum is `d`): raising `a` keeps an input divergent,
and `b`, `c` may be changed freely as long as `d < c < b < a`. (Here `NT` depends only
on `a - d`.) -/
theorem div_mono₄ {a b c d a' b' c' : Int} (hx : ¬ Term a b c d)
    (h1 : c < b) (h2 : d < c) (ha : a ≤ a') (h2' : d < c') (h1' : c' < b') (h0 : b' < a') :
    ¬ Term a' b' c' d := by
  rw [term_iff] at *; unfold NT at *; omega

/-- Leaving the case can break upward closure: `t(4,2,1,0)` diverges, but raising `c`
gives `t(4,2,2,0)`, which is in another case and terminates. -/
theorem leave_case : ¬ Term 4 2 1 0 ∧ Term 4 2 2 0 := by
  rw [term_iff, term_iff]; unfold NT; omega


/-! #### The call graph has a single loop -/

/-- Inversion of a call-by-value evaluation of a non-base call. -/
theorem CBV.inv {a b c d v : Int} (h : CBV a b c d v) (hlt : b < a) :
    ∃ p q r s, CBV (a-1) b c d p ∧ CBV (b-1) c d a q ∧ CBV (c-1) d a b r ∧
      CBV (d-1) a b c s ∧ CBV p q r s v := by
  cases h with
  | base h => omega
  | step _ h1 h2 h3 h4 h5 => exact ⟨_, _, _, _, h1, h2, h3, h4, h5⟩

/-- `Step x y`: evaluating `t(x)` under call-by-value directly makes the call `t(y)`.
The outer call is made only after all four inner calls have returned. -/
inductive Step : Q → Q → Prop
  | inner1 {a b c d : Int} : b < a → Step (a, b, c, d) (a-1, b, c, d)
  | inner2 {a b c d : Int} : b < a → Step (a, b, c, d) (b-1, c, d, a)
  | inner3 {a b c d : Int} : b < a → Step (a, b, c, d) (c-1, d, a, b)
  | inner4 {a b c d : Int} : b < a → Step (a, b, c, d) (d-1, a, b, c)
  | outer {a b c d p q r s : Int} : b < a → CBV (a-1) b c d p → CBV (b-1) c d a q →
      CBV (c-1) d a b r → CBV (d-1) a b c s → Step (a, b, c, d) (p, q, r, s)

/-- Reflexive-transitive closure of `Step`. -/
inductive Reach : Q → Q → Prop
  | refl (x : Q) : Reach x x
  | head {x y z : Q} : Step x y → Reach y z → Reach x z

theorem Reach.tail {x y z : Q} (h : Reach x y) (h' : Step y z) : Reach x z := by
  induction h with
  | refl _ => exact .head h' (.refl _)
  | head hxy _ ih => exact .head hxy (ih h')

def TermQ (x : Q) : Prop := Term x.1 x.2.1 x.2.2.1 x.2.2.2
def NTQ (x : Q) : Prop := NT x.1 x.2.1 x.2.2.1 x.2.2.2

/-- The loop found above, up to shifting: `t(1,0,4,3)` and `t(2,1,0,4)`. -/
def Bad (x : Q) : Prop :=
  (x.2.1 = x.1 - 1 ∧ x.2.2.1 = x.1 + 3 ∧ x.2.2.2 = x.1 + 2) ∨
  (x.2.1 = x.1 - 1 ∧ x.2.2.1 = x.1 - 2 ∧ x.2.2.2 = x.1 + 2)

/-- A terminating call makes only terminating calls. -/
theorem Step.term {x y : Q} (h : Step x y) (hx : TermQ x) : TermQ y := by
  obtain ⟨v, hv⟩ := hx
  cases h with
  | inner1 hlt => obtain ⟨_, _, _, _, h1, -⟩ := hv.inv hlt; exact ⟨_, h1⟩
  | inner2 hlt => obtain ⟨_, _, _, _, -, h2, -⟩ := hv.inv hlt; exact ⟨_, h2⟩
  | inner3 hlt => obtain ⟨_, _, _, _, -, -, h3, -⟩ := hv.inv hlt; exact ⟨_, h3⟩
  | inner4 hlt => obtain ⟨_, _, _, _, -, -, -, h4, -⟩ := hv.inv hlt; exact ⟨_, h4⟩
  | outer hlt g1 g2 g3 g4 =>
    dsimp only at hv
    obtain ⟨_, _, _, _, h1, h2, h3, h4, h5⟩ := hv.inv hlt
    dsimp only [TermQ, Term]
    rw [g1.sound, g2.sound, g3.sound, g4.sound]
    rw [h1.sound, h2.sound, h3.sound, h4.sound] at h5
    exact ⟨v, h5⟩

theorem Reach.term {x y : Q} (h : Reach x y) (hx : TermQ x) : TermQ y := by
  induction h with
  | refl _ => exact hx
  | head hxy _ ih => exact ih (hxy.term hx)

/-- A terminating call has no infinite chain of calls below it. -/
theorem acc_of_cbv {a b c d v : Int} (h : CBV a b c d v) :
    Acc (fun y x => Step x y) (a, b, c, d) := by
  induction h with
  | base hab => exact Acc.intro _ fun y hy => by cases hy <;> omega
  | step hlt h1 h2 h3 h4 _ ih1 ih2 ih3 ih4 ih5 =>
    refine Acc.intro _ fun y hy => ?_
    cases hy with
    | inner1 _ => exact ih1
    | inner2 _ => exact ih2
    | inner3 _ => exact ih3
    | inner4 _ => exact ih4
    | outer _ g1 g2 g3 g4 =>
      rw [g1.sound, g2.sound, g3.sound, g4.sound]
      rw [h1.sound, h2.sound, h3.sound, h4.sound] at ih5
      exact ih5

theorem no_cycle_of_acc {x : Q} (hx : Acc (fun y x => Step x y) x) :
    ∀ y, Step x y → Reach y x → False := by
  induction hx with
  | intro x _ ih =>
    intro y hxy hyx
    cases hyx with
    | refl => exact ih x hxy x hxy (.refl _)
    | head hyz hzx => exact ih y hxy _ hyz (hzx.tail hxy)

/-- From a node of the loop, every non-terminating call stays in the loop. -/
theorem Step.bad {x y : Q} (h : Step x y) (hb : Bad x) (hy : ¬ TermQ y) : Bad y := by
  cases h <;> dsimp only [Bad, TermQ, Term] at hb hy ⊢
  case inner1 hlt => exact absurd ⟨_, CBV.base (by omega)⟩ hy
  case inner2 hlt => exact absurd ⟨_, CBV.base (by omega)⟩ hy
  case inner3 hlt => exact absurd ⟨_, CBV.base (by omega)⟩ hy
  case inner4 a b c d hlt =>
    rcases hb with hb | hb
    · omega
    · exact absurd (term_of_not_nt _ _ _ _ (by unfold NT; omega)) hy
  case outer a b c d p q r s hlt g1 g2 g3 g4 =>
    rcases hb with hb | hb
    · exact absurd g4 (fun h => not_nt_of_cbv h (by unfold NT; omega))
    · obtain ⟨e1, e2, e3, e4⟩ := outer_2104 hb
      rw [g1.sound, g2.sound, g3.sound, g4.sound, e1, e2, e3, e4]
      omega

theorem Reach.bad {w z : Q} (h : Reach w z) (hnt : ∀ u, Reach u z → ¬ TermQ u)
    (hb : Bad w) : Bad z := by
  induction h with
  | refl _ => exact hb
  | head hwu huz ih => exact ih hnt (hwu.bad hb (hnt _ huz))

/-! #### The potential: the measure `v`

On non-terminating inputs `v0 = 1`, so only `(v1, v2, v3)` = (spread, `[b > c > d]`,
sum − 4·min) matter here; `v4` is never needed. -/

/-- Along every call between non-terminating inputs outside the loop, `v` strictly
decreases. -/
theorem Step.phi {x y : Q} (h : Step x y) (hx : NTQ x) (hy : NTQ y) (hb : ¬ Bad x) :
    VLt y x := by
  cases h with
  | inner1 hlt =>
    have := hy.1; dsimp only at this
    unfold VLt v0 v1 v2 v3 v4; dsimp only; repeat' split
    all_goals omega
  | inner2 hlt =>
    have := hy.1; dsimp only at this
    unfold VLt v0 v1 v2 v3 v4; dsimp only; repeat' split
    all_goals omega
  | inner3 hlt =>
    have := hy.1; dsimp only at this
    unfold VLt v0 v1 v2 v3 v4; dsimp only; repeat' split
    all_goals omega
  | inner4 hlt =>
    have := hy.1; dsimp only at this
    unfold VLt v0 v1 v2 v3 v4; dsimp only; repeat' split
    all_goals omega
  | @outer a b c d p q r s hlt g1 g2 g3 g4 =>
    -- an `NT` call whose inner calls all terminate is a shift of `(2,1,0,4)` or `(4,2,1,0)`
    dsimp only [Bad, NTQ] at hb hx
    rcases nt_inner hx with h | h | h | h | h | h
    · exact absurd h (not_nt_of_cbv g1)
    · exact absurd h (not_nt_of_cbv g2)
    · exact absurd h (not_nt_of_cbv g3)
    · exact absurd h (not_nt_of_cbv g4)
    · omega
    · obtain ⟨e1, e2, e3, e4⟩ := outer_4210 h
      rw [g1.sound, g2.sound, g3.sound, g4.sound, e1, e2, e3, e4]
      unfold VLt v0 v1 v2 v3 v4; dsimp only; repeat' split
      all_goals omega

theorem phi_le_of_reach {w x : Q} (hw : Reach w x)
    (good : ∀ u, Reach u x → NTQ u ∧ ¬ Bad u) : VLe x w := by
  induction hw with
  | refl _ => right; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | @head w u _ hwu huz ih =>
    have h1 := hwu.phi (good w (.head hwu huz)).1 (good u huz).1 (good w (.head hwu huz)).2
    have h2 := ih good
    unfold VLe VLt at *
    omega

/-- **The only loop of call-by-value evaluation.** If the call `t(x)` calls `t(y)`,
which (through some chain of calls) calls `t(x)` again, then `x` is a shift of
`(1,0,4,3)` or of `(2,1,0,4)`. So up to shifting, the only loop is
`t(1,0,4,3) → t(2,1,0,4) → t(1,0,4,3)`. -/
theorem only_loop {x y : Q} (hxy : Step x y) (hyx : Reach y x) : Bad x := by
  have hx : ¬ TermQ x := fun ⟨_, hv⟩ => no_cycle_of_acc (acc_of_cbv hv) y hxy hyx
  have hnt : ∀ w, Reach w x → ¬ TermQ w := fun w hw ht => hx (hw.term ht)
  apply Classical.byContradiction
  intro hbad
  have good : ∀ w, Reach w x → NTQ w ∧ ¬ Bad w := fun w hw =>
    ⟨Classical.byContradiction fun h => hnt w hw (term_of_not_nt _ _ _ _ h),
     fun hb => hbad (hw.bad hnt hb)⟩
  have h1 := hxy.phi (good x (.refl x)).1 (good y hyx).1 (good x (.refl x)).2
  have h2 := phi_le_of_reach hyx good
  unfold VLe VLt at *
  omega

/-- The loop does exist (for every shift `m`). -/
theorem loop_exists (m : Int) :
    Step (m+1, m, m+4, m+3) (m+2, m+1, m, m+4) ∧
    Step (m+2, m+1, m, m+4) (m+1, m, m+4, m+3) := by
  constructor
  · have := Step.inner4 (a := m+1) (b := m) (c := m+4) (d := m+3) (by omega)
    rwa [show m + 3 - 1 = m + 2 by omega] at this
  · obtain ⟨s, hs⟩ := term_of_not_nt (m+4-1) (m+2) (m+1) m (by unfold NT; omega)
    have es : s = m + 3 := by
      rw [hs.sound]; have := F_spec (m+4-1) (m+2) (m+1) m; omega
    subst es
    exact Step.outer (by omega) (CBV.base (by omega)) (CBV.base (by omega))
      (CBV.base (by omega)) hs

/-! ### Why `v` cannot also be the termination measure

The proof of `term_of_not_nt` needs a measure that decreases along *every* call made
by a terminating non-base input, including its outer call. For the inner calls `v`
works (a computer check found no exception, not even the shifts of `(1,0,3,3)`), but
it fails for outer calls, in infinite families such as
`(k,1,0,2) ⟶ (2,0,2,k)`, `(k,1,0,3) ⟶ (3,0,3,k)` and `(k,k-1,0,0) ⟶ (k-1,0,0,k)`.
The smallest counterexamples are below. Conversely, the termination measure `ν`, whose
second component is the class (1, 2 or 3), cannot replace `v` in the loop part
(`cls_not_potential`). -/

/-- The outer call of a terminating non-base input, with the closed-form values. -/
theorem step_outer_F {a b c d : Int} (hlt : b < a) (hn : ¬ NT a b c d) :
    Step (a, b, c, d) (F (a-1) b c d, F (b-1) c d a, F (c-1) d a b, F (d-1) a b c) := by
  obtain ⟨p, hp⟩ := term_of_not_nt (a-1) b c d (fun h => hn (nt_of_nt1 h))
  obtain ⟨q, hq⟩ := term_of_not_nt (b-1) c d a (fun h => hn (nt_of_nt2 hlt h))
  obtain ⟨r, hr⟩ := term_of_not_nt (c-1) d a b (fun h => hn (nt_of_nt3 hlt h))
  obtain ⟨s, hs⟩ := term_of_not_nt (d-1) a b c (fun h => hn (nt_of_nt4 hlt h))
  have ep := hp.sound; have eq := hq.sound; have er := hr.sound; have es := hs.sound
  subst ep eq er es
  exact Step.outer hlt hp hq hr hs

/-- **Counterexample 1.** `t(2,1,0,0)` terminates (it is not `NT`), and its outer call
is `t(1,0,0,2)` (the inner calls return `1, 0, 0, 2`). Both inputs have
`v = (1, 2, 0, 3, 1)`, so `v` does not strictly decrease along this call. -/
theorem v_counterexample₁ :
    TermQ (2, 1, 0, 0) ∧ Step (2, 1, 0, 0) (1, 0, 0, 2) ∧ ¬ VLt (1, 0, 0, 2) (2, 1, 0, 0) ∧
    VLe (1, 0, 0, 2) (2, 1, 0, 0) := by
  have hn : ¬ NT 2 1 0 0 := by unfold NT; omega
  have hs := step_outer_F (by omega) hn
  simp only [F] at hs
  refine ⟨term_of_not_nt 2 1 0 0 hn, by simpa using hs, ?_, ?_⟩
  · unfold VLt v0 v1 v2 v3 v4; decide
  · unfold VLe VLt v0 v1 v2 v3 v4; decide

/-- **Counterexample 2.** `t(3,2,0,0)` terminates, and its outer call `t(2,0,0,3)` has a
*larger* `v`: `(1, 3, 0, 5, 2)` against `(1, 3, 0, 5, 1)`. -/
theorem v_counterexample₂ :
    TermQ (3, 2, 0, 0) ∧ Step (3, 2, 0, 0) (2, 0, 0, 3) ∧ VLt (3, 2, 0, 0) (2, 0, 0, 3) := by
  have hn : ¬ NT 3 2 0 0 := by unfold NT; omega
  have hs := step_outer_F (by omega) hn
  simp only [F] at hs
  refine ⟨term_of_not_nt 3 2 0 0 hn, by simpa using hs, ?_⟩
  unfold VLt v0 v1 v2 v3 v4; decide

/-- **The class cannot replace `[b > c > d]` in the loop part.** `t(1,0,4,4)` and its
fourth inner call `t(3,1,0,4)` are both non-terminating, `(1,0,4,4)` is not on the loop,
and the spread stays `4`, but the class goes up from `1` to `2`. So the measure `ν` of
`term_of_not_nt` does not decrease along this call. -/
theorem cls_not_potential :
    NTQ (1, 0, 4, 4) ∧ NTQ (3, 1, 0, 4) ∧ Step (1, 0, 4, 4) (3, 1, 0, 4) ∧ ¬ Bad (1, 0, 4, 4) ∧
    v1 (1, 0, 4, 4) = v1 (3, 1, 0, 4) ∧ cls (1, 0, 4, 4) < cls (3, 1, 0, 4) := by
  refine ⟨by unfold NTQ NT; dsimp only; omega, by unfold NTQ NT; dsimp only; omega, ?_,
    by unfold Bad; dsimp only; omega,
    by unfold v1; decide, by unfold cls; decide⟩
  have := Step.inner4 (a := 1) (b := 0) (c := 4) (d := 4) (by omega)
  simpa using this

end GTarai
