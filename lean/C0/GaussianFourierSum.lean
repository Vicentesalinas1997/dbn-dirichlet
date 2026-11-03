import C0.FiniteFourier
import C0.Prop48Remark42
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# Gaussian evaluation of the finite Fourier sum

This module integrates the finite Fourier polynomial from `FiniteFourier`
term by term along the saddle line and identifies its value with `-K_m`.
It also proves the corresponding weighted cotangent-kernel integral on a
fixed nonresonant branch, using the finite Fourier identity and a no-pole
argument. The contour translation and residue calculation remain separate.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace DirichletHeat.C0.GaussianFourierSum

open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.Prop48Remark42

/-- The finite phase sum `T_m(δ)` from the manuscript, with the character
shown as an argument. -/
def gaussianFourierT (m : ℕ) (χ : ℕ → ℂ) (δ : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (4 * m + 1),
    beta (4 * m) r * gaussSum m χ r *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * (δ : ℂ) / (m : ℂ) -
        (Real.pi : ℂ) * Complex.I * (r : ℂ) ^ 2 / (8 * (m : ℂ)))

/-- The coefficient `K_m` from the manuscript. -/
def gaussianFourierK (m : ℕ) (χ : ℕ → ℂ) (δ : ℝ) : ℂ :=
  lineDirection / (2 * (Real.sqrt (2 * (m : ℝ)) : ℂ)) *
    gaussianFourierT m χ δ

/-- The finite Fourier polynomial evaluated on the saddle line. -/
def gaussianFourierModeSumIntegrand
    (m : ℕ) (χ : ℕ → ℂ) (δ : ℝ) (u : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (4 * m + 1),
    beta (4 * m) r * gaussSum m χ r *
      lineGaussianModeIntegrand m r (δ : ℂ) u

/-- The cotangent-kernel integrand after parameterizing the saddle line,
including the factor `(exp(4π i x)-1)/(2π i)` from the finite Fourier
identity. -/
def cotangentKernelLineIntegrand
    (m : ℕ) (χ : ℕ → ℂ) (δ : ℝ) (u : ℝ) : ℂ :=
  lineGaussian m u *
    ((Complex.exp (4 * (Real.pi : ℂ) * Complex.I *
        ((δ : ℂ) + lineDirection * (u : ℂ))) - 1) *
      cotangentKernel m χ ((δ : ℂ) + lineDirection * (u : ℂ)) /
      (2 * (Real.pi : ℂ) * Complex.I))

/-- On the saddle line, the pointwise finite Fourier identity identifies the
cotangent integrand with the finite Gaussian mode sum, provided the line
avoids all cotangent poles. -/
theorem cotangentKernelLineIntegrand_eq_scaled_modeSum
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ)
    (hnoPole : ∀ u : ℝ, ∀ k ∈ Finset.Icc 1 (2 * m),
      saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k ≠ 1)
    (u : ℝ) :
    cotangentKernelLineIntegrand m χ δ u =
      (1 / (2 * (m : ℂ))) * gaussianFourierModeSumIntegrand m χ δ u := by
  let x : ℂ := (δ : ℂ) + lineDirection * (u : ℂ)
  have hFourier := exponentialKernel_fourier_identity m hm χ x (hnoPole u)
  change lineGaussian m u *
      ((Complex.exp (4 * (Real.pi : ℂ) * Complex.I * x) - 1) *
        cotangentKernel m χ x / (2 * (Real.pi : ℂ) * Complex.I)) = _
  rw [hFourier]
  unfold gaussianFourierModeSumIntegrand
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  dsimp [lineGaussianModeIntegrand]
  change lineGaussian m u *
      ((1 / (2 * (m : ℂ))) *
        (beta (4 * m) r *
          Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * x /
            (m : ℂ)) * gaussSum m χ r)) =
      1 / (2 * (m : ℂ)) *
        (beta (4 * m) r * gaussSum m χ r *
          (lineGaussian m u * Complex.exp
            ((Real.pi : ℂ) * Complex.I * (r : ℂ) *
              ((δ : ℂ) + lineDirection * (u : ℂ)) / (m : ℂ))))
  rw [show x = (δ : ℂ) + lineDirection * (u : ℂ) by rfl]
  ring

/-- A saddle line whose real crossing is not an integer avoids the poles of
the cotangent kernel at every point. The proof uses the characterization of
the complex exponential's period lattice. -/
theorem saddleLine_noPole_of_not_int
    (m : ℕ) (hm : 0 < m) (δ : ℝ)
    (hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ)))
    (u : ℝ) (k : ℕ) :
    saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k ≠ 1 := by
  let x : ℂ := (δ : ℂ) + lineDirection * (u : ℂ)
  let e : ℂ := (Real.pi : ℂ) * Complex.I * (x - (k : ℂ)) / (m : ℂ)
  intro hexp
  have h_exp : Complex.exp e = 1 := by
    simpa [e, x, saddleExponential] using hexp
  have hnorm := congrArg (fun z : ℂ => ‖z‖) h_exp
  have hrexp : Real.exp e.re = 1 := by
    simpa only [Complex.norm_exp, norm_one] using hnorm
  have hre : e.re = 0 := by
    apply Real.exp_injective
    simpa using hrexp
  have hformula : e.re = -(Real.pi / (m : ℝ)) * x.im := by
    dsimp [e]
    have hden : (m : ℂ) = (m : ℝ) := by push_cast; rfl
    rw [hden, Complex.div_ofReal_re]
    have hnum : (((Real.pi : ℂ) * Complex.I) * (x - (k : ℂ))).re =
        -Real.pi * x.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hnum]
    ring
  have hcoeff : Real.pi / (m : ℝ) ≠ 0 := by
    apply div_ne_zero Real.pi_ne_zero
    exact_mod_cast (Nat.ne_of_gt hm)
  have hx_im : x.im = 0 := by
    rw [hformula] at hre
    have hmul : (Real.pi / (m : ℝ)) * x.im = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hcoeff
  have hdir_im : lineDirection.im ≠ 0 := by
    intro hzero
    have himsq : (lineDirection * lineDirection).im = 1 := by
      rw [← pow_two, lineDirection_sq]
      simp
    have him0 : (0 : ℝ) = 1 := by
      simp [Complex.mul_im, hzero] at himsq
    exact zero_ne_one him0
  have hu : u = 0 := by
    have hx' : lineDirection.im * u = 0 := by
      dsimp [x] at hx_im
      simpa [Complex.add_im, Complex.mul_im] using hx_im
    exact (mul_eq_zero.mp hx').resolve_left hdir_im
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h_exp
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero hpi Complex.I_ne_zero
  have hx0 : x = (δ : ℂ) := by
    dsimp [x]
    simp [hu]
  have hδk : (δ : ℂ) - (k : ℂ) = (n : ℂ) * (2 * (m : ℂ)) := by
    have hmul := congrArg (fun z : ℂ => (m : ℂ) * z) hn
    dsimp [e] at hmul
    rw [hx0] at hmul
    field_simp [hmC, hpiI] at hmul
    calc
      _ = (m : ℂ) * (n : ℂ) * 2 := hmul
      _ = (n : ℂ) * (2 * (m : ℂ)) := by ring
  have hδreal : δ - (k : ℝ) = (n : ℝ) * (2 * (m : ℝ)) := by
    have h := congrArg Complex.re hδk
    simpa using h
  apply hδ
  refine ⟨(k : ℤ) + n * ((2 * m : ℕ) : ℤ), ?_⟩
  push_cast
  linarith [hδreal]

/-- A real number strictly between consecutive integers is not an integer. -/
theorem real_not_integer_of_between_consecutive_ints
    (M : ℤ) (δ : ℝ) (hleft : (M : ℝ) < δ)
    (hright : δ < ((M + 1 : ℤ) : ℝ)) :
    δ ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
  rintro ⟨n, hn⟩
  rw [← hn] at hleft hright
  change (M : ℝ) < (n : ℝ) at hleft
  change (n : ℝ) < ((M + 1 : ℤ) : ℝ) at hright
  have hMn : M < n := by exact_mod_cast hleft
  have hnM : n < M + 1 := by exact_mod_cast hright
  omega

/-- Each shifted Gaussian mode is integrable. The proof rewrites it as a
complex quadratic exponential with negative real quadratic coefficient. -/
theorem lineGaussianMode_integrable
    (m : ℕ) (hm : 0 < m) (r : ℕ) (δ : ℂ) :
    Integrable (fun u : ℝ => lineGaussianModeIntegrand m r δ u) := by
  let q : ℝ := 2 * Real.pi / (m : ℝ)
  let b : ℂ := -(q : ℂ)
  let c : ℂ := (Real.pi : ℂ) * Complex.I * (r : ℂ) * lineDirection / (m : ℂ)
  let d : ℂ := (Real.pi : ℂ) * Complex.I * (r : ℂ) * δ / (m : ℂ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hb : b.re < 0 := by simp [b, neg_lt_zero.mpr hq]
  have hfun :
      (fun u : ℝ => lineGaussianModeIntegrand m r δ u) =
        fun u : ℝ => Complex.exp
          (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d) := by
    funext u
    have hphase :
        (Real.pi : ℂ) * Complex.I * (r : ℂ) *
            (δ + lineDirection * (u : ℂ)) / (m : ℂ) =
          c * (u : ℂ) + d := by dsimp [c, d]; ring
    have hgauss := lineGaussian_eq_real_gaussian m hm u
    dsimp [lineGaussianModeIntegrand]
    rw [hgauss, hphase, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [b, q]
    push_cast
    ring_nf
  rw [hfun]
  exact integrable_cexp_quadratic' hb c d

/-- The integral of the finite Fourier polynomial is the positive Gaussian
factor times the phase sum `T_m`. -/
theorem gaussianFourierModeSum_integral
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ) :
    (∫ u : ℝ, gaussianFourierModeSumIntegrand m χ δ u) =
      (Real.sqrt ((m : ℝ) / 2) : ℂ) * gaussianFourierT m χ δ := by
  unfold gaussianFourierModeSumIntegrand
  rw [MeasureTheory.integral_finsetSum]
  · unfold gaussianFourierT
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [integral_const_mul,
      lineGaussianMode_integral m hm r (δ : ℂ)]
    ring
  · intro r hr
    exact (lineGaussianMode_integrable m hm r (δ : ℂ)).const_mul
      (beta (4 * m) r * gaussSum m χ r)

/-- The orientation and normalization in the Fourier identity turn the
finite Gaussian sum into exactly `-K_m`. -/
theorem orientedGaussianFourierModeSum_eq_negK
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ) :
    -(lineDirection / (2 * (m : ℂ))) *
        (∫ u : ℝ, gaussianFourierModeSumIntegrand m χ δ u) =
      -gaussianFourierK m χ δ := by
  rw [gaussianFourierModeSum_integral m hm χ δ]
  unfold gaussianFourierK
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hroot :
      Real.sqrt ((m : ℝ) / 2) * Real.sqrt (2 * (m : ℝ)) = (m : ℝ) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ) / 2) (2 * (m : ℝ))]
    have hsq : (m : ℝ) / 2 * (2 * (m : ℝ)) = (m : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs, abs_of_pos hmR]
  have hrootpos : 0 < Real.sqrt (2 * (m : ℝ)) :=
    Real.sqrt_pos.2 (by positivity)
  have hcoefR :
      (Real.sqrt ((m : ℝ) / 2)) / (2 * (m : ℝ)) =
        1 / (2 * Real.sqrt (2 * (m : ℝ))) := by
    have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmR
    have hsne : Real.sqrt (2 * (m : ℝ)) ≠ 0 := ne_of_gt hrootpos
    have hcommroot : Real.sqrt (2 * (m : ℝ)) = Real.sqrt ((m : ℝ) * 2) := by
      congr 1
      ring
    field_simp [hmne, hsne]
    nlinarith [hroot, hcommroot]
  have hcoefC :
      (Real.sqrt ((m : ℝ) / 2) : ℂ) / (2 * (m : ℂ)) =
        (1 : ℂ) / (2 * (Real.sqrt (2 * (m : ℝ)) : ℂ)) := by
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hcoefR
    norm_num at hc ⊢
    exact hc
  have hcoef :
      lineDirection / (2 * (m : ℂ)) *
          (Real.sqrt ((m : ℝ) / 2) : ℂ) =
        lineDirection / (2 * (Real.sqrt (2 * (m : ℝ)) : ℂ)) := by
    calc
      lineDirection / (2 * (m : ℂ)) *
          (Real.sqrt ((m : ℝ) / 2) : ℂ) =
        lineDirection * ((Real.sqrt ((m : ℝ) / 2) : ℂ) /
          (2 * (m : ℂ))) := by ring
      _ = lineDirection *
          ((1 : ℂ) / (2 * (Real.sqrt (2 * (m : ℝ)) : ℂ))) := by rw [hcoefC]
      _ = lineDirection / (2 * (Real.sqrt (2 * (m : ℝ)) : ℂ)) := by ring
  calc
    -(lineDirection / (2 * (m : ℂ))) *
        ((Real.sqrt ((m : ℝ) / 2) : ℂ) * gaussianFourierT m χ δ) =
      -((lineDirection / (2 * (m : ℂ))) *
        (Real.sqrt ((m : ℝ) / 2) : ℂ)) * gaussianFourierT m χ δ := by ring
    _ = -((lineDirection / (2 * (Real.sqrt (2 * (m : ℝ)) : ℂ))) *
        gaussianFourierT m χ δ) := by
      rw [hcoef]
      ring

/-- Integral bridge from the cotangent kernel to `-K_m` under an explicit
no-pole hypothesis. The branch-level theorem below discharges that hypothesis
when the real crossing lies strictly between consecutive integers. -/
theorem orientedCotangentKernelIntegral_eq_negK
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ)
    (hnoPole : ∀ u : ℝ, ∀ k ∈ Finset.Icc 1 (2 * m),
      saddleExponential m ((δ : ℂ) + lineDirection * (u : ℂ)) k ≠ 1) :
    Integrable (cotangentKernelLineIntegrand m χ δ) ∧
      -lineDirection * (∫ u : ℝ, cotangentKernelLineIntegrand m χ δ u) =
        -gaussianFourierK m χ δ := by
  have hpointwise : ∀ u : ℝ,
      cotangentKernelLineIntegrand m χ δ u =
        (1 / (2 * (m : ℂ))) * gaussianFourierModeSumIntegrand m χ δ u := by
    intro u
    exact cotangentKernelLineIntegrand_eq_scaled_modeSum m hm χ δ hnoPole u
  have hIntegrand :
      (fun u : ℝ => cotangentKernelLineIntegrand m χ δ u) =ᵐ[volume]
        fun u : ℝ => (1 / (2 * (m : ℂ))) *
          gaussianFourierModeSumIntegrand m χ δ u :=
    Filter.Eventually.of_forall hpointwise
  have hModeIntegrable :
      Integrable (fun u : ℝ => (1 / (2 * (m : ℂ))) *
        gaussianFourierModeSumIntegrand m χ δ u) := by
    have hsum : Integrable (gaussianFourierModeSumIntegrand m χ δ) := by
      unfold gaussianFourierModeSumIntegrand
      apply MeasureTheory.integrable_finsetSum _
      intro r hr
      exact (lineGaussianMode_integrable m hm r (δ : ℂ)).const_mul
        (beta (4 * m) r * gaussSum m χ r)
    exact hsum.const_mul (1 / (2 * (m : ℂ)))
  have hKernelIntegrable := hModeIntegrable.congr hIntegrand.symm
  have hIntegral :
      (∫ u : ℝ, cotangentKernelLineIntegrand m χ δ u) =
        (1 / (2 * (m : ℂ))) *
          (∫ u : ℝ, gaussianFourierModeSumIntegrand m χ δ u) := by
    rw [integral_congr_ae hIntegrand, integral_const_mul]
  refine ⟨hKernelIntegrable, ?_⟩
  calc
    -lineDirection * (∫ u : ℝ, cotangentKernelLineIntegrand m χ δ u) =
        -(lineDirection / (2 * (m : ℂ))) *
          (∫ u : ℝ, gaussianFourierModeSumIntegrand m χ δ u) := by
      rw [hIntegral]
      ring
    _ = -gaussianFourierK m χ δ :=
      orientedGaussianFourierModeSum_eq_negK m hm χ δ

/-- On a nonresonant branch with `M < δ < M+1`, the saddle line avoids the
cotangent poles, and the oriented weighted-kernel integral is `-K_m`. -/
theorem orientedCotangentKernelIntegral_eq_negK_of_branch
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (M : ℤ) (δ : ℝ)
    (hleft : (M : ℝ) < δ) (hright : δ < ((M + 1 : ℤ) : ℝ)) :
    Integrable (cotangentKernelLineIntegrand m χ δ) ∧
      -lineDirection * (∫ u : ℝ, cotangentKernelLineIntegrand m χ δ u) =
        -gaussianFourierK m χ δ := by
  apply orientedCotangentKernelIntegral_eq_negK m hm χ δ
  intro u k hk
  exact saddleLine_noPole_of_not_int m hm δ
    (real_not_integer_of_between_consecutive_ints M δ hleft hright) u k

#print axioms lineGaussianMode_integrable
#print axioms gaussianFourierModeSum_integral
#print axioms orientedGaussianFourierModeSum_eq_negK
#print axioms cotangentKernelLineIntegrand_eq_scaled_modeSum
#print axioms saddleLine_noPole_of_not_int
#print axioms real_not_integer_of_between_consecutive_ints
#print axioms orientedCotangentKernelIntegral_eq_negK
#print axioms orientedCotangentKernelIntegral_eq_negK_of_branch

end DirichletHeat.C0.GaussianFourierSum

end
