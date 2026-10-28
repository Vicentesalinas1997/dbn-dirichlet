import C0.Step01TaylorCancellation
import Mathlib.Analysis.Asymptotics.Ring

/-!
# The constant value in the saddle-point factor from Lemma 4.7

This file records the actual factor `g(τ,z)` from the manuscript and proves
that its removable extension has value `1` at `τ = 0`. This verifies the
normalization used to identify the leading contour coefficient. The analytic
extension and its Taylor coefficient are proved in
`Lemma47AnalyticExtension.lean`.
-/

set_option autoImplicit false

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace DirichletHeat.C0.Lemma47Normalization

/-- The increment `2 i τ z` in the logarithm in Lemma 4.7. -/
def logIncrement (z τ : ℂ) : ℂ := 2 * Complex.I * τ * z

/-- The exponent in the manuscript's saddle-point factor `g(τ,z)`, before
removing its apparent singularity at `τ = 0`. -/
def manuscriptExponent (m : ℕ) (σ τ z : ℂ) : ℂ :=
  -(σ + Complex.I / (8 * (m : ℂ) * τ ^ 2)) *
      Complex.log (1 + logIncrement z τ)
    - z / (4 * τ * (m : ℂ)) + Complex.I * z ^ 2 / (4 * (m : ℂ))

/-- The exponent after the linear and quadratic Taylor terms have cancelled.
The inverse is taken separately so the expression is defined at zero as well. -/
def regularizedExponent (m : ℕ) (σ τ z : ℂ) : ℂ :=
  -σ * Complex.log (1 + logIncrement z τ)
    - (Complex.I / (8 * (m : ℂ))) * (τ⁻¹) ^ 2 *
      (Complex.log (1 + logIncrement z τ) - logIncrement z τ
        + (logIncrement z τ) ^ 2 / 2)

/-- The regularized saddle-point factor, defined also at its removable point. -/
def regularizedG (m : ℕ) (σ τ z : ℂ) : ℂ :=
  Complex.exp (regularizedExponent m σ τ z)

/-- The original factor from the manuscript, defined away from its apparent
singularity by exponentiating the unregularized expression. -/
def manuscriptG (m : ℕ) (σ τ z : ℂ) : ℂ :=
  Complex.exp (manuscriptExponent m σ τ z)

private theorem logIncrement_tendsto (z : ℂ) :
    Tendsto (fun τ : ℂ => logIncrement z τ) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun τ : ℂ => (2 * Complex.I * z) * τ)
      (𝓝 0) (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℂ => 2 * Complex.I * z)
        (𝓝 0) (𝓝 (2 * Complex.I * z))).mul
        (tendsto_id : Tendsto (fun τ : ℂ => τ) (𝓝 0) (𝓝 0)))
  convert h using 1
  funext τ
  simp [logIncrement]
  ring

private theorem logIncrement_isBigO (z : ℂ) :
    (fun τ : ℂ => logIncrement z τ) =O[𝓝 0] fun τ => τ := by
  have h := (isBigO_refl (fun τ : ℂ => τ) (𝓝 (0 : ℂ))).const_mul_left
    (2 * Complex.I * z)
  convert h using 1
  funext τ
  simp [logIncrement]
  ring

private theorem log_one_add_isBigO_self :
    (fun w : ℂ => Complex.log (1 + w)) =O[𝓝 0] fun w => w := by
  have hrem := Complex.log_sub_self_isBigO
  have hid := isBigO_refl (fun w : ℂ => w) (𝓝 (0 : ℂ))
  have hquad : (fun w : ℂ => w ^ 2) =O[𝓝 0] fun w => w := by
    simpa [pow_two] using hid.mul (tendsto_id.isBigO_one ℂ)
  have h := (hrem.trans hquad).add hid
  simpa only [sub_add_cancel] using h

private theorem logIncrement_log_isBigO (z : ℂ) :
    (fun τ : ℂ => Complex.log (1 + logIncrement z τ)) =O[𝓝 0] fun τ => τ := by
  exact (log_one_add_isBigO_self.comp_tendsto (logIncrement_tendsto z)).trans
    (logIncrement_isBigO z)

private theorem logIncrement_remainder_isBigO (z : ℂ) :
    (fun τ : ℂ => Complex.log (1 + logIncrement z τ) - logIncrement z τ
      + (logIncrement z τ) ^ 2 / 2) =O[𝓝 0] fun τ => τ ^ 3 := by
  have hlog := (Complex.log_sub_logTaylor_isBigO 2).comp_tendsto
    (logIncrement_tendsto z)
  have hq := (logIncrement_isBigO z).pow 3
  have h := hlog.trans hq
  have hpoly (w : ℂ) : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
    simpa [DirichletHeat.C0.Step01.logTaylor2] using
      (DirichletHeat.C0.Step01.logTaylor2_eq w)
  have h' : (fun τ : ℂ =>
      Complex.log (1 + logIncrement z τ) -
        Complex.logTaylor 3 (logIncrement z τ)) =O[𝓝 0] fun τ => τ ^ 3 := by
    simpa [Function.comp_def] using h
  convert h' using 1
  funext τ
  rw [hpoly]
  ring

private theorem remainder_mul_inverse_sq_isBigO (z : ℂ) :
    (fun τ : ℂ =>
      (Complex.log (1 + logIncrement z τ) - logIncrement z τ
        + (logIncrement z τ) ^ 2 / 2) * (τ⁻¹) ^ 2) =O[𝓝 0] fun τ => τ := by
  have hrem := logIncrement_remainder_isBigO z
  have hinv := isBigO_refl (fun τ : ℂ => (τ⁻¹) ^ 2) (𝓝 (0 : ℂ))
  have h := hrem.mul hinv
  have hcancel : (fun τ : ℂ => τ ^ 3 * (τ⁻¹) ^ 2) = fun τ => τ := by
    funext τ
    by_cases hτ : τ = 0
    · simp [hτ]
    · field_simp [hτ]
  rw [hcancel] at h
  exact h

/-- For nonzero `τ`, the regularized expression is exactly the exponent
written in the manuscript. -/
theorem manuscriptExponent_eq_regularized
    (m : ℕ) (hm : 0 < m) (σ τ z : ℂ) (hτ : τ ≠ 0) :
    manuscriptExponent m σ τ z = regularizedExponent m σ τ z := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  rw [manuscriptExponent, regularizedExponent]
  unfold logIncrement
  field_simp [hmC, hτ]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Away from zero, the manuscript's factor agrees with its regularized
extension. -/
theorem manuscriptG_eq_regularizedG
    (m : ℕ) (hm : 0 < m) (σ τ z : ℂ) (hτ : τ ≠ 0) :
    manuscriptG m σ τ z = regularizedG m σ τ z := by
  simp [manuscriptG, regularizedG,
    manuscriptExponent_eq_regularized m hm σ τ z hτ]

/-- The exponent in the regularized expression tends to zero. -/
theorem regularizedExponent_tendsto_zero
    (m : ℕ) (σ z : ℂ) :
    Tendsto (fun τ : ℂ => regularizedExponent m σ τ z) (𝓝 0) (𝓝 0) := by
  have hlog := (logIncrement_log_isBigO z).const_mul_left (-σ)
  have hrem := (remainder_mul_inverse_sq_isBigO z).const_mul_left
    (-(Complex.I / (8 * (m : ℂ))))
  have h := hlog.add hrem
  have hsmall := h.trans_tendsto tendsto_id
  convert hsmall using 1
  funext τ
  simp [regularizedExponent, inv_pow, mul_assoc, mul_comm]
  ring

/-- The regularized factor tends to one; this is the value of the constant
term in the saddle-point expansion from Lemma 4.7. -/
theorem regularizedG_tendsto_one
    (m : ℕ) (σ z : ℂ) :
    Tendsto (fun τ : ℂ => regularizedG m σ τ z) (𝓝 0) (𝓝 1) := by
  have h := (Complex.continuous_exp.tendsto 0).comp
    (regularizedExponent_tendsto_zero m σ z)
  simpa [regularizedG, Function.comp_def] using h

/-- The original saddle-point factor tends to one when approached through its
punctured domain. -/
theorem manuscriptG_tendsto_one
    (m : ℕ) (hm : 0 < m) (σ z : ℂ) :
    Tendsto (fun τ : ℂ => manuscriptG m σ τ z) (𝓝[≠] 0) (𝓝 1) := by
  have hlim : Tendsto (fun τ : ℂ => regularizedG m σ τ z)
      (𝓝[≠] 0) (𝓝 1) :=
    (regularizedG_tendsto_one m σ z).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  exact (manuscriptG_eq_regularizedG m hm σ τ z (by simpa using hτ)).symm

/-- At the removable point itself, the regularized factor has the value one. -/
theorem regularizedG_at_zero (m : ℕ) (σ z : ℂ) :
    regularizedG m σ 0 z = 1 := by
  simp [regularizedG, regularizedExponent, logIncrement]

#print axioms manuscriptExponent_eq_regularized
#print axioms manuscriptG_eq_regularizedG
#print axioms regularizedExponent_tendsto_zero
#print axioms regularizedG_tendsto_one
#print axioms manuscriptG_tendsto_one
#print axioms regularizedG_at_zero

end DirichletHeat.C0.Lemma47Normalization

end
