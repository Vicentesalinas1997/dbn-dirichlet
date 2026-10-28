import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# C₀, step 1: cancellation in the quadratic Taylor model

This file proves the exact algebraic cancellation in the exponent of `g`
after replacing `log (1 + q)` by its Taylor polynomial through degree two.
It is an early algebraic checkpoint. The later module
`Lemma47AnalyticExtension.lean` proves the analytic extension and the
identification of its constant coefficient `P₀` with one.
-/

set_option autoImplicit false

noncomputable section

namespace DirichletHeat.C0.Step01

/-- The degree-two Taylor polynomial of `log (1 + q)`. -/
def logTaylor2 (q : ℂ) : ℂ := Complex.logTaylor 3 q

/-- The logarithmic increment used in the saddle-point exponent. -/
def increment (τ z : ℂ) : ℂ := 2 * Complex.I * τ * z

/-- The exponent obtained by substituting the degree-two logarithm polynomial
in the definition of `g` from the manuscript. -/
def truncatedExponent (m σ τ z : ℂ) : ℂ :=
  -(σ + Complex.I / (8 * m * τ ^ 2)) * logTaylor2 (increment τ z)
    - z / (4 * τ * m) + Complex.I * z ^ 2 / (4 * m)

/-- After cancellation, only the term multiplied by `σ` remains. -/
def reducedExponent (σ τ z : ℂ) : ℂ :=
  -σ * (increment τ z - (increment τ z) ^ 2 / 2)

/-- The library's logarithm Taylor polynomial through degree two is
`q - q^2/2`. -/
theorem logTaylor2_eq (q : ℂ) : logTaylor2 q = q - q ^ 2 / 2 := by
  norm_num [logTaylor2, Complex.logTaylor, Finset.sum_range_succ]
  ring

/-- Exact cancellation of the `τ⁻¹` and constant quadratic terms in the
manuscript's exponent. The nonzero assumptions are precisely those needed
to interpret the original quotient expression algebraically. -/
theorem truncatedExponent_eq_reducedExponent
    (m σ τ z : ℂ) (hm : m ≠ 0) (hτ : τ ≠ 0) :
    truncatedExponent m σ τ z = reducedExponent σ τ z := by
  rw [truncatedExponent, reducedExponent, logTaylor2_eq]
  unfold increment
  field_simp [hm, hτ]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The reduced exponent has zero constant term at `τ = 0`. -/
theorem reducedExponent_at_zero (σ z : ℂ) :
    reducedExponent σ 0 z = 0 := by
  simp [reducedExponent, increment]

/-- Consequently, exponentiating this reduced constant term gives value one.
The complete analytic power-series argument is in
`Lemma47AnalyticExtension.lean`. -/
theorem exp_reducedExponent_at_zero (σ z : ℂ) :
    Complex.exp (reducedExponent σ 0 z) = 1 := by
  rw [reducedExponent_at_zero]
  simp

#print axioms logTaylor2_eq
#print axioms truncatedExponent_eq_reducedExponent
#print axioms reducedExponent_at_zero
#print axioms exp_reducedExponent_at_zero

end DirichletHeat.C0.Step01

end
