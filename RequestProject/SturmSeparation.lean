import Mathlib

noncomputable section

open Real

/-- A function `y : ℝ → ℝ` is a (classical) solution of the second-order linear ODE
    `y'' + q(t) y' + p(t) y = 0` on all of `ℝ`, where `q` and `p` are given
    coefficient functions.  We require `y` to be twice continuously differentiable. -/
def IsSolnOfODE (y q p : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 y ∧
    ∀ t : ℝ, deriv (deriv y) t + q t * deriv y t + p t * y t = 0

/-- The **Wronskian** of two functions `y₁, y₂ : ℝ → ℝ` at a point `t`. -/
def wronskian (y₁ y₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  y₁ t * deriv y₂ t - y₂ t * deriv y₁ t

/-- Two functions `y₁, y₂` are **linearly independent solutions** of the ODE
    `y'' + q(t) y' + p(t) y = 0`.  Linear independence of solutions is
    characterised by the Wronskian being everywhere non-zero. -/
def AreLinIndepSolns (y₁ y₂ q p : ℝ → ℝ) : Prop :=
  IsSolnOfODE y₁ q p ∧ IsSolnOfODE y₂ q p ∧ ∀ t, wronskian y₁ y₂ t ≠ 0

/-- `α` and `β` are **consecutive zeros** of a function `y`:
    `y(α) = y(β) = 0`, `α < β`, and `y` does not vanish at any point
    strictly between `α` and `β`. -/
def AreConsecutiveZeros (y : ℝ → ℝ) (α β : ℝ) : Prop :=
  α < β ∧ y α = 0 ∧ y β = 0 ∧ ∀ t, α < t → t < β → y t ≠ 0

/-- **Sturm Expelling Theorem** (`thm:expelling`).
    Suppose `y₁` and `y₂` are linearly independent solutions of the ODE
    `y'' + q(t) y' + p(t) y = 0` with `q, p` continuous.
    Then between any two consecutive zeros of `y₁`, the function `y₂`
    must have **at least one** zero. -/
def thm_expelling : Prop :=
  ∀ (y₁ y₂ q p : ℝ → ℝ),
    Continuous q →
    Continuous p →
    AreLinIndepSolns y₁ y₂ q p →
    ∀ α β, AreConsecutiveZeros y₁ α β →
      ∃ γ, α < γ ∧ γ < β ∧ y₂ γ = 0

/-- **Sturm Complete Separation Conjecture** (`conj:complete`).
    Under the same hypotheses as `thm_expelling`, between any two
    consecutive zeros of `y₁`, the function `y₂` has **exactly one** zero. -/
def conj_complete : Prop :=
  ∀ (y₁ y₂ q p : ℝ → ℝ),
    Continuous q →
    Continuous p →
    AreLinIndepSolns y₁ y₂ q p →
    ∀ α β, AreConsecutiveZeros y₁ α β →
      ∃! γ, α < γ ∧ γ < β ∧ y₂ γ = 0

end
