import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# Closed-form coefficient and translation remark

This module formalizes the translation in Remark 4.1 and the algebraic
conclusion of Proposition 4.8. The line integral is parameterized over `ℝ`
with its orientation recorded explicitly. The representation in Lemma 4.7
is used as the definition of the leading coefficient in this module.
The zero-frequency Gaussian integral and the shifted Gaussian Fourier modes
are proved here. The contour deformation, finite residue calculation, and
branch-jump limits are proved in `FixedBranchContour`,
`FiniteContourIdentity`, and `UnitBranchJump`.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory

namespace DirichletHeat.C0.Prop48Remark42

/-- The direction of the oriented saddle line `x = δ + exp(iπ/4) u`. -/
def lineDirection : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / 4)

/-- The Gaussian factor on the saddle line, after writing `x = δ + v u`. -/
def lineGaussian (m : ℕ) (u : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
    (lineDirection * (u : ℂ)) ^ 2)

/-- The oriented saddle-line integral of the Gaussian alone. The minus sign
records that the contour is traversed in the direction opposite to increasing
the real parameter `u`. -/
def orientedGaussianIntegral (m : ℕ) : ℂ :=
  -lineDirection * ∫ u : ℝ, lineGaussian m u

/-- The `r`th Fourier mode on the oriented saddle line, parameterized over
the real variable `u`. -/
def lineGaussianModeIntegrand (m r : ℕ) (δ : ℂ) (u : ℝ) : ℂ :=
  lineGaussian m u * Complex.exp
    ((Real.pi : ℂ) * Complex.I * (r : ℂ) *
      (δ + lineDirection * (u : ℂ)) / (m : ℂ))

/-- The oriented contour integral of the `r`th Fourier mode. -/
def orientedGaussianModeIntegral (m r : ℕ) (δ : ℂ) : ℂ :=
  -lineDirection * ∫ u : ℝ, lineGaussianModeIntegrand m r δ u

/-- The square of the direction `exp(iπ/4)` is `i`. -/
theorem lineDirection_sq : lineDirection ^ 2 = Complex.I := by
  unfold lineDirection
  rw [← Complex.exp_nat_mul]
  have harg :
      ((2 : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ) / 4) =
        (Real.pi : ℂ) / 2 * Complex.I := by ring
  rw [harg, Complex.exp_pi_div_two_mul_I]

/-- In the real parameter, the saddle-line Gaussian is the ordinary real
Gaussian with coefficient `2π/m`. -/
theorem lineGaussian_eq_real_gaussian (m : ℕ) (hm : 0 < m) (u : ℝ) :
    lineGaussian m u =
      (Real.exp (-(2 * Real.pi / (m : ℝ)) * u ^ 2) : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have harg :
      (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
          (lineDirection * (u : ℂ)) ^ 2 =
        (-(2 * Real.pi / (m : ℝ)) * u ^ 2 : ℝ) := by
    rw [mul_pow, lineDirection_sq]
    push_cast
    field_simp [hmC]
    rw [Complex.I_sq]
    ring
  unfold lineGaussian
  rw [harg, ← Complex.ofReal_exp]

/-- The unsigned real-parameter integral equals `sqrt(m/2)`. -/
theorem lineGaussian_integral (m : ℕ) (hm : 0 < m) :
    (∫ u : ℝ, lineGaussian m u) =
      (Real.sqrt ((m : ℝ) / 2) : ℂ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hf :
      (fun u : ℝ => lineGaussian m u) =
        fun u => (Real.exp (-(2 * Real.pi / (m : ℝ)) * u ^ 2) : ℂ) := by
    funext u
    exact lineGaussian_eq_real_gaussian m hm u
  rw [hf, integral_complex_ofReal, integral_gaussian]
  have hscale : Real.pi / (2 * Real.pi / (m : ℝ)) = (m : ℝ) / 2 := by
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hmR]
  rw [hscale]

/-- The oriented Gaussian contour integral equals the value in the manuscript:
`-exp(iπ/4) * sqrt(m/2)`. -/
theorem orientedGaussianIntegral_value (m : ℕ) (hm : 0 < m) :
    orientedGaussianIntegral m =
      -lineDirection * (Real.sqrt ((m : ℝ) / 2) : ℂ) := by
  unfold orientedGaussianIntegral
  rw [lineGaussian_integral m hm]

/-- The linear-phase Gaussian integral obtained from the `r`th Fourier mode.
This is the completed-square formula for the saddle-line parametrization. -/
theorem lineGaussianMode_integral (m : ℕ) (hm : 0 < m) (r : ℕ) (δ : ℂ) :
    (∫ u : ℝ, lineGaussianModeIntegrand m r δ u) =
      (Real.sqrt ((m : ℝ) / 2) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * δ / (m : ℂ) -
          (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (8 * (m : ℂ))) := by
  let q : ℝ := 2 * Real.pi / (m : ℝ)
  let b : ℂ := -(q : ℂ)
  let c : ℂ := (Real.pi : ℂ) * Complex.I * (r : ℂ) * lineDirection / (m : ℂ)
  let d : ℂ := (Real.pi : ℂ) * Complex.I * (r : ℂ) * δ / (m : ℂ)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hpiC : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hb : b.re < 0 := by
    simp [b, neg_lt_zero.mpr hq]
  have hfun :
      (fun u : ℝ => lineGaussianModeIntegrand m r δ u) =
        fun u : ℝ => Complex.exp
          (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d) := by
    funext u
    have hphase :
        (Real.pi : ℂ) * Complex.I * (r : ℂ) *
            (δ + lineDirection * (u : ℂ)) / (m : ℂ) =
          c * (u : ℂ) + d := by
      dsimp [c, d]
      ring
    have hgauss := lineGaussian_eq_real_gaussian m hm u
    dsimp [lineGaussianModeIntegrand]
    rw [hgauss, hphase, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [b, q]
    push_cast
    ring_nf
  rw [hfun, integral_cexp_quadratic hb c d]
  have hrootArg : (Real.pi : ℂ) / -b = ((m : ℝ) / 2 : ℂ) := by
    dsimp [b, q]
    rw [neg_neg]
    field_simp [hmC, hpiC]
    simp [hmC]
    ring
  have hroot :
      ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) =
        (Real.sqrt ((m : ℝ) / 2) : ℂ) := by
    rw [hrootArg]
    have hbase : ((m : ℝ) : ℂ) / 2 = (((m : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hbase]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow (by positivity : 0 ≤ (m : ℝ) / 2)
      (1 / 2 : ℝ), Real.sqrt_eq_rpow]
  have hexp : d - c ^ 2 / (4 * b) =
      (Real.pi : ℂ) * Complex.I * (r : ℂ) * δ / (m : ℂ) -
        (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (8 * (m : ℂ)) := by
    dsimp [b, c, d, q]
    rw [div_pow, mul_pow, mul_pow, mul_pow, lineDirection_sq, Complex.I_sq]
    field_simp [hmC, hpiC]
    ring_nf
    push_cast
    field_simp [hmR, hmC]
    ring
  rw [hroot, hexp]

/-- Including the orientation and Jacobian gives the shifted Gaussian integral
for the `r`th mode. -/
theorem orientedGaussianModeIntegral_value
    (m : ℕ) (hm : 0 < m) (r : ℕ) (δ : ℂ) :
    orientedGaussianModeIntegral m r δ =
      -lineDirection * (Real.sqrt ((m : ℝ) / 2) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * δ / (m : ℂ) -
          (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (8 * (m : ℂ))) := by
  unfold orientedGaussianModeIntegral
  rw [lineGaussianMode_integral m hm r δ]
  ring

/-- The oriented contour integral, parameterized by `u` increasing from
`-∞` to `+∞`; the leading minus sign records the manuscript's opposite
contour orientation. -/
def contourJ (m : ℕ) (W : ℂ → ℂ) (δ : ℂ) : ℂ :=
  -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ u : ℝ, lineGaussian m u * W (δ + lineDirection * (u : ℂ))

/-- The kernel translation law used in Remark 4.1. -/
def KernelShift (m : ℕ) (W : ℂ → ℂ) : Prop :=
  ∀ x, W (x + (m : ℂ)) = (-1 : ℂ) ^ m * W x

/-- Translating the saddle by one conductor multiplies the contour integral
by the sign in the kernel translation law. -/
theorem contourJ_shift (m : ℕ) (W : ℂ → ℂ) (hW : KernelShift m W)
    (δ : ℂ) :
    contourJ m W (δ + (m : ℂ)) = (-1 : ℂ) ^ m * contourJ m W δ := by
  unfold contourJ
  have hline : (fun u : ℝ =>
      lineGaussian m u * W (δ + (m : ℂ) + lineDirection * (u : ℂ))) =
      fun u => (-1 : ℂ) ^ m *
        (lineGaussian m u * W (δ + lineDirection * (u : ℂ))) := by
    funext u
    rw [show δ + (m : ℂ) + lineDirection * (u : ℂ) =
      (δ + lineDirection * (u : ℂ)) + (m : ℂ) by ring]
    rw [hW]
    ring
  rw [hline, integral_const_mul]
  ring

/-- The saddle parameter corresponding to the manuscript's `N` and `p`.
Here `p` is represented by its real value, then coerced to the complex plane. -/
def saddleDelta (m N : ℕ) (p : ℝ) : ℂ :=
  (N : ℂ) + ((m : ℂ) - (p : ℂ)) / 2

/-- Lemma 4.7 identifies the leading coefficient with this phase times
the contour integral. We record that normalization as a definition here. -/
def leadingC0 (m N : ℕ) (W : ℂ → ℂ) (p : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
    contourJ m W (saddleDelta m N p)

/-- The parameter `N = m k` shifts the saddle by exactly `m k`. -/
theorem saddleDelta_multiple (m k : ℕ) (p : ℝ) :
    saddleDelta m (m * k) p = saddleDelta m 0 p + (m * k : ℂ) := by
  simp [saddleDelta]
  ring

/-- Iterating the one-step contour translation gives the sign `(-1)^N`
when `N` is a nonnegative multiple of the conductor. -/
theorem contourJ_shift_multiple (m k : ℕ) (W : ℂ → ℂ)
    (hW : KernelShift m W) (δ : ℂ) :
    contourJ m W (δ + (m * k : ℂ)) =
      (-1 : ℂ) ^ (m * k) * contourJ m W δ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkcast : (m * (k + 1) : ℂ) = (m * k : ℂ) + (m : ℂ) := by
        ring
      simp only [Nat.cast_succ]
      rw [hkcast, show δ + ((m * k : ℂ) + (m : ℂ)) =
        (δ + (m * k : ℂ)) + (m : ℂ) by ring]
      rw [contourJ_shift m W hW, ih, Nat.mul_succ, pow_add]
      ring

/-- Remark 4.1: under the kernel shift law, the leading coefficient at
`N = m k` differs from its value at `N = 0` by `(-1)^N`. -/
theorem leadingC0_shift_multiple (m k : ℕ) (W : ℂ → ℂ)
    (hW : KernelShift m W) (p : ℝ) :
    leadingC0 m (m * k) W p =
      (-1 : ℂ) ^ (m * k) * leadingC0 m 0 W p := by
  unfold leadingC0
  rw [saddleDelta_multiple, contourJ_shift_multiple m k W hW]
  ring

/-- The algebraic conclusion of Proposition 4.8, once its contour-shift
and Gaussian-integral identities have been established. -/
theorem closedFormula_from_contour_identities
    (J R K ρ : ℂ)
    (hcontour : (1 - ρ) * J = R - ρ * K)
    (hρ : ρ ≠ 1) :
    J = (R - ρ * K) / (1 - ρ) := by
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hρ))).2
  simpa [mul_comm] using hcontour

/-- Combining the algebraic part of Proposition 4.8 with the normalization
of Lemma 4.7 gives the corresponding formula for the leading coefficient.
The input `hcontour` is the analytic identity established by the contour
shift and Gaussian-integral calculations in the manuscript. -/
theorem leadingC0_closedFormula
    (m N : ℕ) (W : ℂ → ℂ) (p : ℝ) (R K ρ : ℂ)
    (hcontour : (1 - ρ) * contourJ m W (saddleDelta m N p) = R - ρ * K)
    (hρ : ρ ≠ 1) :
    leadingC0 m N W p =
      Complex.exp (-Complex.I * (Real.pi : ℂ) / 8) *
        ((R - ρ * K) / (1 - ρ)) := by
  rw [leadingC0, closedFormula_from_contour_identities
    (contourJ m W (saddleDelta m N p)) R K ρ hcontour hρ]

#print axioms contourJ_shift
#print axioms contourJ_shift_multiple
#print axioms leadingC0_shift_multiple
#print axioms closedFormula_from_contour_identities
#print axioms leadingC0_closedFormula
#print axioms lineDirection_sq
#print axioms lineGaussian_eq_real_gaussian
#print axioms lineGaussian_integral
#print axioms orientedGaussianIntegral_value
#print axioms lineGaussianMode_integral
#print axioms orientedGaussianModeIntegral_value

end DirichletHeat.C0.Prop48Remark42

end
