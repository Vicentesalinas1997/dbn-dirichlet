import C0.VariableWidthCauchy
import C0.RegularizedCotangent
import C0.ContourShiftAlgebra
import C0.GaussianFourierSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A fixed contour inside one branch

This module moves the Gaussian saddle to the midpoint contour of a branch.
The deformation uses Cauchy's theorem on the pole-free strip and proves the
vanishing of its two connectors from the Gaussian tail estimate.
-/

set_option autoImplicit false
noncomputable section

set_option maxHeartbeats 500000

open MeasureTheory
open Filter
open scoped Interval
open scoped Topology

namespace DirichletHeat.C0.FixedBranchContour

open DirichletHeat.C0.Prop48Remark42
open DirichletHeat.C0.ContourShiftAlgebra
open DirichletHeat.C0.CotangentResidue
open DirichletHeat.C0.FiniteFourier
open DirichletHeat.C0.GaussianFourierSum
open DirichletHeat.C0.RegularizedCotangent

private theorem linePoint_not_integer (m : ℕ) (_hm : 0 < m) (δ : ℝ)
    (hδ : δ ∉ Set.range (fun n : ℤ => (n : ℝ))) (u : ℝ) :
    ((δ : ℂ) + lineDirection * (u : ℂ)) ∉
      Set.range (fun n : ℤ => (n : ℂ)) := by
  intro hz
  obtain ⟨n, hn⟩ := hz
  have him : lineDirection.im * u = 0 := by
    have h := congrArg Complex.im hn
    simpa using h
  have hu : u = 0 := (mul_eq_zero.mp him).resolve_left lineDirection_im_pos.ne'
  apply hδ
  refine ⟨n, ?_⟩
  have h := congrArg Complex.re hn
  simpa [hu] using h

/-- Integrability of the Gaussian-weighted cotangent kernel on a parallel
line whose crossing differs from the Gaussian center by at most one half. -/
theorem fixedGaussianShiftIntegrand_integrable
    (m : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ s : ℝ)
    (hcross : δ + s ∉ Set.range (fun n : ℤ => (n : ℝ))) :
    Integrable (fun u : ℝ => fixedGaussianShiftIntegrand m
      (cotangentKernel m χ) (δ : ℂ) s u) := by
  let b : ℂ := (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * lineDirection ^ 2
  let c : ℂ := (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
    (2 * (s : ℂ) * lineDirection)
  let d : ℂ := (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) * (s : ℂ) ^ 2
  let E : ℝ → ℂ := fun u => Complex.exp (b * (u : ℂ) ^ 2 + c * (u : ℂ) + d)
  let x : ℝ → ℂ := fun u => ((δ + s : ℝ) : ℂ) + lineDirection * (u : ℂ)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbval : b = (-(2 * Real.pi / (m : ℝ)) : ℝ) := by
    dsimp [b]
    rw [lineDirection_sq]
    push_cast
    field_simp [hmC, hpi]
    rw [Complex.I_sq]
  have hbre : 0 < (-b).re := by
    rw [hbval]
    simp
    positivity
  have hexp : ∀ u : ℝ,
      (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
        ((s : ℂ) + lineDirection * (u : ℂ)) ^ 2 =
          b * (u : ℂ) ^ 2 + c * (u : ℂ) + d := by
    intro u
    dsimp [b, c, d]
    ring
  have hEint : Integrable E := by
    simpa [E, neg_neg] using (integrable_cexp_quadratic hbre c d)
  have hline_nonint : ∀ u : ℝ, x u ∉ Set.range (fun n : ℤ => (n : ℂ)) := by
    intro u hz
    apply hcross
    obtain ⟨n, hn⟩ := hz
    have him : lineDirection.im * u = 0 := by
      have h := congrArg Complex.im hn
      simpa [x] using h
    have hu : u = 0 := (mul_eq_zero.mp him).resolve_left lineDirection_im_pos.ne'
    refine ⟨n, ?_⟩
    have h := congrArg Complex.re hn
    simpa [x, hu] using h
  have hkernelBound := cotangentKernel_norm_bounded_on_saddleLine m hm χ
    (δ + s) hcross
  obtain ⟨K, hK, hKbound⟩ := hkernelBound
  let Wline : ℝ → ℂ := fun u => cotangentKernel m χ (x u)
  have hW : ∀ u : ℝ, ‖Wline u‖ ≤ K := by
    intro u
    exact hKbound u
  have hWmeas : AEStronglyMeasurable Wline := by
    have hcont : Continuous Wline := by
      apply continuous_iff_continuousAt.mpr
      intro u
      have hdiff := cotangentKernel_differentiableAt_of_not_int m hm χ (hline_nonint u)
      exact hdiff.continuousAt.comp (by fun_prop)
    exact hcont.aestronglyMeasurable
  have hEmeas : AEStronglyMeasurable E := hEint.aestronglyMeasurable
  have hprod : Integrable (fun u : ℝ => E u * Wline u) := by
    have hmajor : Integrable (fun u : ℝ => K * ‖E u‖) := hEint.norm.const_mul K
    apply hmajor.mono' (hEmeas.mul hWmeas)
    filter_upwards with u
    calc
      ‖E u * Wline u‖ = ‖E u‖ * ‖Wline u‖ := norm_mul _ _
      _ ≤ ‖E u‖ * K := mul_le_mul_of_nonneg_left (hW u) (norm_nonneg _)
      _ = K * ‖E u‖ := by ring
  have hfun : (fun u : ℝ => fixedGaussianShiftIntegrand m
      (cotangentKernel m χ) (δ : ℂ) s u) = fun u => E u * Wline u := by
    funext u
    dsimp [fixedGaussianShiftIntegrand, E, x, Wline]
    rw [hexp u]
    congr 1
    congr 2
    push_cast
    ring
  exact hfun ▸ hprod

/-- Every point of the segment from an interior point of a unit branch to
its midpoint remains strictly inside that branch. -/
private theorem branch_segment_inside (M : ℕ) (δ θ : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    (M : ℝ) < δ + ((M : ℝ) + 1 / 2 - δ) * θ ∧
      δ + ((M : ℝ) + 1 / 2 - δ) * θ < (M : ℝ) + 1 := by
  constructor <;> nlinarith

/-- A Gaussian centered at `c-s`, evaluated on the fixed line through `c`,
has an integrable majorant uniform for `|s| ≤ 1`. -/
private theorem midpointGaussian_norm_bound (m : ℕ) (hm : 0 < m)
    (c s u : ℝ) (hs : |s| ≤ 1) :
    ‖saddleGaussian m (c - s)
        ((c : ℂ) + lineDirection * (u : ℂ))‖ ≤
      Real.exp (4 * (Real.pi / (m : ℝ))) *
        Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hm))
  have hsdiv : |s / (m : ℝ)| ≤ 1 / (m : ℝ) := by
    rw [abs_div, abs_of_pos hmR]
    exact div_le_div_of_nonneg_right hs (le_of_lt hmR)
  have htheta : |s / (m : ℝ)| ≤ 1 := by
    have hone : 1 / (m : ℝ) ≤ 1 := (div_le_one hmR).2 hm1
    exact le_trans hsdiv hone
  have hpoint : ContourTail.stripPoint m (c - s) u (s / (m : ℝ)) =
      (c : ℂ) + lineDirection * (u : ℂ) := by
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    dsimp [ContourTail.stripPoint]
    push_cast
    field_simp [hmC]
    ring_nf
  have hnorm := ContourTail.saddleGaussian_strip_norm m hm
    (c - s) (s / (m : ℝ)) u
  rw [hpoint] at hnorm
  have him : |lineDirection.im| ≤ 1 := by
    calc
      |lineDirection.im| ≤ ‖lineDirection‖ := Complex.abs_im_le_norm _
      _ = 1 := by
        unfold lineDirection
        rw [Complex.norm_exp]
        simp
  have hlinAbs : |4 * Real.pi * (s / (m : ℝ)) *
      lineDirection.im * u| ≤ 4 * (Real.pi / (m : ℝ)) * |u| := by
    have hfactor : |4 * Real.pi * (s / (m : ℝ)) *
        lineDirection.im * u| =
        (4 * Real.pi) * |s / (m : ℝ)| *
          |lineDirection.im| * |u| := by
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    calc
      |4 * Real.pi * (s / (m : ℝ)) * lineDirection.im * u|
          = (4 * Real.pi) * |s / (m : ℝ)| *
              |lineDirection.im| * |u| := hfactor
      _ ≤ (4 * Real.pi) * (1 / (m : ℝ)) * 1 * |u| := by
            gcongr
      _ = 4 * (Real.pi / (m : ℝ)) * |u| := by ring
  have hlin : -4 * Real.pi * (s / (m : ℝ)) * lineDirection.im * u ≤
      4 * (Real.pi / (m : ℝ)) * |u| := by
    calc
      _ ≤ |-4 * Real.pi * (s / (m : ℝ)) * lineDirection.im * u| := le_abs_self _
      _ = |4 * Real.pi * (s / (m : ℝ)) * lineDirection.im * u| := by
        have hneg : -4 * Real.pi * (s / (m : ℝ)) * lineDirection.im * u =
            -(4 * Real.pi * (s / (m : ℝ)) * lineDirection.im * u) := by ring
        rw [hneg, abs_neg]
      _ ≤ _ := hlinAbs
  have hquad : -2 * (Real.pi / (m : ℝ)) * u ^ 2 +
      4 * (Real.pi / (m : ℝ)) * |u| ≤
      4 * (Real.pi / (m : ℝ)) - (Real.pi / (m : ℝ)) * u ^ 2 := by
    have hbase : -(u ^ 2) + 4 * |u| ≤ 4 := by
      nlinarith [sq_nonneg (|u| - 2), sq_abs u]
    have hmul := mul_le_mul_of_nonneg_left hbase
      (le_of_lt (div_pos Real.pi_pos hmR))
    nlinarith
  have hexp : -(2 * Real.pi / (m : ℝ)) * u ^ 2 -
      4 * Real.pi * (s / (m : ℝ)) * lineDirection.im * u ≤
      4 * (Real.pi / (m : ℝ)) -
        (Real.pi / (m : ℝ)) * u ^ 2 := by
    have hcoef : 2 * Real.pi / (m : ℝ) =
        2 * (Real.pi / (m : ℝ)) := by ring
    rw [hcoef]
    nlinarith [hlin, hquad]
  rw [hnorm]
  calc
    Real.exp (-(2 * Real.pi / (m : ℝ)) * u ^ 2 -
        4 * Real.pi * (s / (m : ℝ)) * lineDirection.im * u)
        ≤ Real.exp (4 * (Real.pi / (m : ℝ)) -
            (Real.pi / (m : ℝ)) * u ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (4 * (Real.pi / (m : ℝ))) *
          Real.exp (-(Real.pi / (m : ℝ)) * u ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            ring

/-- The integral on a fixed midpoint line varies continuously as the
Gaussian center moves across the endpoints of the branch. -/
theorem midpointContour_continuousAt
    (m M : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (d : ℝ)
    (hs₀ : |(M : ℝ) + 1 / 2 - d| < 1) :
    ContinuousAt
      (fun δ : ℝ => fixedGaussianShiftContour m
        (cotangentKernel m χ) (δ : ℂ) ((M : ℝ) + 1 / 2 - δ)) d := by
  let c : ℝ := (M : ℝ) + 1 / 2
  let W : ℂ → ℂ := cotangentKernel m χ
  let s₀ : ℝ := c - d
  let F : ℝ → ℝ → ℂ := fun s u =>
    saddleGaussian m (c - s) ((c : ℂ) + lineDirection * (u : ℂ)) *
      W ((c : ℂ) + lineDirection * (u : ℂ))
  have hc : c ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
    apply real_not_integer_of_between_consecutive_ints (M : ℤ) c
    · dsimp [c]
      norm_num
    · dsimp [c]
      norm_num
  have hlineNoInt : ∀ u : ℝ,
      ((c : ℂ) + lineDirection * (u : ℂ)) ∉
        Set.range (fun n : ℤ => (n : ℂ)) := by
    intro u
    exact linePoint_not_integer m hm c hc u
  obtain ⟨K, hK, hKbound⟩ :=
    cotangentKernel_norm_bounded_on_saddleLine m hm χ c hc
  let q : ℝ := Real.pi / (m : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  let bound : ℝ → ℝ := fun u =>
    (K * Real.exp (4 * q)) * Real.exp (-q * u ^ 2)
  have hboundInt : Integrable bound := by
    dsimp [bound]
    exact (integrable_exp_neg_mul_sq hq).const_mul (K * Real.exp (4 * q))
  have hsNear : ∀ᶠ s : ℝ in 𝓝 s₀, |s| ≤ 1 := by
    have hsabs : |s₀| < 1 := by simpa [s₀, c] using hs₀
    have hmem : s₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [Set.mem_Ioo]
      rcases abs_lt.mp hsabs with ⟨hl, hr⟩
      exact ⟨hl, hr⟩
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    rw [Set.mem_Ioo] at hs
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hmeas : ∀ᶠ s : ℝ in 𝓝 s₀, AEStronglyMeasurable (F s) := by
    filter_upwards with s
    have hgauss : Continuous (fun u : ℝ =>
        saddleGaussian m (c - s) ((c : ℂ) + lineDirection * (u : ℂ))) := by
      unfold saddleGaussian
      fun_prop
    have hkernel : Continuous (fun u : ℝ =>
        W ((c : ℂ) + lineDirection * (u : ℂ))) := by
      change Continuous (fun u : ℝ => cotangentKernel m χ
        ((c : ℂ) + lineDirection * (u : ℂ)))
      apply continuous_iff_continuousAt.mpr
      intro u
      have hline : ContinuousAt (fun v : ℝ =>
          (c : ℂ) + lineDirection * (v : ℂ)) u := by fun_prop
      have hK : ContinuousAt (cotangentKernel m χ)
          ((c : ℂ) + lineDirection * (u : ℂ)) :=
        (cotangentKernel_differentiableAt_of_not_int m hm χ
          (hlineNoInt u)).continuousAt
      have hcomp := ContinuousAt.comp
        (f := fun v : ℝ => (c : ℂ) + lineDirection * (v : ℂ))
        (x := u) (g := cotangentKernel m χ) hK hline
      simpa only [Function.comp_def] using hcomp
    exact (hgauss.mul hkernel).aestronglyMeasurable
  have hnorm : ∀ᶠ s : ℝ in 𝓝 s₀, ∀ᵐ u : ℝ, ‖F s u‖ ≤ bound u := by
    filter_upwards [hsNear] with s hs
    refine ae_of_all _ fun u => ?_
    have hgauss := midpointGaussian_norm_bound m hm c s u hs
    have hkernel := hKbound u
    calc
      ‖F s u‖ =
          ‖saddleGaussian m (c - s)
            ((c : ℂ) + lineDirection * (u : ℂ))‖ *
          ‖W ((c : ℂ) + lineDirection * (u : ℂ))‖ := by
            simp [F, norm_mul]
      _ ≤ (Real.exp (4 * q) * Real.exp (-q * u ^ 2)) * K := by
            exact mul_le_mul_of_nonneg_right hgauss (norm_nonneg _)
              |>.trans (mul_le_mul_of_nonneg_left hkernel
                (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
      _ = bound u := by dsimp [bound]; ring
  have hpoint : ∀ u : ℝ, ContinuousAt (fun s : ℝ => F s u) s₀ := by
    intro u
    dsimp [F]
    unfold saddleGaussian
    fun_prop
  have hcontInt : Tendsto (fun s : ℝ => ∫ u : ℝ, F s u)
      (𝓝 s₀) (𝓝 (∫ u : ℝ, F s₀ u)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := 𝓝 s₀) (F := F) (f := F s₀) bound
      hmeas hnorm hboundInt (ae_of_all _ fun u => (hpoint u).tendsto)
  let G : ℝ → ℂ := fun s => fixedGaussianShiftContour m W
    ((c - s : ℝ) : ℂ) s
  have hGdef : G = fun s =>
      -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ u : ℝ, F s u := by
    funext s
    change -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
        (∫ u : ℝ, fixedGaussianShiftIntegrand m W
          ((c - s : ℝ) : ℂ) s u) =
      -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
        (∫ u : ℝ, F s u)
    have hfun : (fun u : ℝ => fixedGaussianShiftIntegrand m W
        ((c - s : ℝ) : ℂ) s u) = F s := by
      funext u
      have hdisp : (s : ℂ) + lineDirection * (u : ℂ) =
          ((c : ℂ) + lineDirection * (u : ℂ)) - ((c - s : ℝ) : ℂ) := by
        push_cast
        ring
      have harg : ((c - s : ℝ) : ℂ) + (s : ℂ) +
          lineDirection * (u : ℂ) =
          (c : ℂ) + lineDirection * (u : ℂ) := by
        push_cast
        ring
      change Complex.exp
          ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
            ((s : ℂ) + lineDirection * (u : ℂ)) ^ 2) *
          W (((c - s : ℝ) : ℂ) + (s : ℂ) + lineDirection * (u : ℂ)) =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (m : ℂ)) *
          (((c : ℂ) + lineDirection * (u : ℂ)) - ((c - s : ℝ) : ℂ)) ^ 2) *
          W ((c : ℂ) + lineDirection * (u : ℂ))
      rw [hdisp, harg]
    exact congrArg (fun g : ℝ → ℂ =>
      -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ u : ℝ, g u) hfun
  have hGcont : ContinuousAt G s₀ := by
    rw [hGdef]
    exact continuousAt_const.mul hcontInt
  have hsMap : Tendsto (fun δ : ℝ => c - δ) (𝓝 d) (𝓝 s₀) := by
    have hcont : Continuous fun δ : ℝ => c - δ := by fun_prop
    simpa [s₀] using hcont.continuousAt.tendsto
  have hcomp := hGcont.tendsto.comp hsMap
  have hfun : (fun δ : ℝ => fixedGaussianShiftContour m
      (cotangentKernel m χ) (δ : ℂ)
      ((M : ℝ) + 1 / 2 - δ)) = (fun δ : ℝ => G (c - δ)) := by
    funext δ
    simp [G, W, c]
  rw [hfun]
  exact hcomp

/-- Moving the Gaussian saddle within a fixed unit branch does not change
the contour integral when the contour is kept at the branch midpoint. -/
theorem midpointContour_eq_contourJ_on_branch
    (m M : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) (δ : ℝ)
    (hδ₀ : (M : ℝ) < δ) (hδ₁ : δ < (M : ℝ) + 1) :
    fixedGaussianShiftContour m (cotangentKernel m χ) (δ : ℂ)
        ((M : ℝ) + 1 / 2 - δ) =
      contourJ m (cotangentKernel m χ) (δ : ℂ) := by
  let h : ℝ := (M : ℝ) + 1 / 2 - δ
  let W : ℂ → ℂ := cotangentKernel m χ
  let F : ℂ → ℂ := fun z => saddleGaussian m δ z * W z
  let top : ℝ → ℂ := fun u =>
    fixedGaussianShiftIntegrand m W (δ : ℂ) h u
  let bottom : ℝ → ℂ := fun u =>
    lineGaussian m u * W ((δ : ℂ) + lineDirection * (u : ℂ))
  have hshift : |h| ≤ 1 / 2 := by
    dsimp [h]
    rw [abs_le]
    constructor <;> linarith
  have hmidpoint : (M : ℝ) < (M : ℝ) + 1 / 2 ∧
      (M : ℝ) + 1 / 2 < (M : ℝ) + 1 := by constructor <;> linarith
  have hcross : δ + h ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
    apply real_not_integer_of_between_consecutive_ints (M : ℤ) (δ + h)
    · simpa [h] using hmidpoint.1
    · simpa [h] using hmidpoint.2
  have hdelta : δ ∉ Set.range (fun n : ℤ => (n : ℝ)) :=
    real_not_integer_of_between_consecutive_ints (M : ℤ) δ
      (by exact_mod_cast hδ₀) (by exact_mod_cast hδ₁)
  have hF : ∀ x, 0 ≤ x.2 → x.2 ≤ 1 →
      DifferentiableAt ℂ F (VariableWidthCauchy.vMap h δ x) := by
    intro x hθ₀ hθ₁
    have hcrossInt := branch_segment_inside M δ x.2 hδ₀ hδ₁ hθ₀ hθ₁
    have hcrossNoInt : δ + h * x.2 ∉ Set.range (fun n : ℤ => (n : ℝ)) := by
      apply real_not_integer_of_between_consecutive_ints (M : ℤ) (δ + h * x.2)
      · simpa [h] using hcrossInt.1
      · simpa [h] using hcrossInt.2
    have hpoint : VariableWidthCauchy.vMap h δ x =
        ((δ + h * x.2 : ℝ) : ℂ) + lineDirection * (x.1 : ℂ) := by
      dsimp [VariableWidthCauchy.vMap, h]
      push_cast
      ring
    rw [hpoint]
    have hnoInt := linePoint_not_integer m hm (δ + h * x.2) hcrossNoInt x.1
    exact (saddleGaussian_mul_kernel_differentiableAt_of_not_int
      m hm χ δ hnoInt)
  have htopInt : Integrable top := by
    dsimp [top, W]
    exact fixedGaussianShiftIntegrand_integrable m hm χ δ h hcross
  have hbottomInt : Integrable bottom := by
    dsimp [bottom, W]
    exact cotangentKernel_line_integrand_integrable m hm χ δ hdelta
  have htopEq (R : ℝ) :
      (∫ u : ℝ in -R..R,
        VariableWidthCauchy.vG h δ F (u, 1)) =
        -lineDirection * (∫ u : ℝ in -R..R, top u) := by
    have hpoint (u : ℝ) : VariableWidthCauchy.vG h δ F (u, 1) =
        -lineDirection * top u := by
      have hmap : VariableWidthCauchy.vMap h δ (u, 1) =
          ((δ + h : ℝ) : ℂ) + lineDirection * (u : ℂ) := by
        dsimp [VariableWidthCauchy.vMap]
        push_cast
        ring
      have hdispl : VariableWidthCauchy.vMap h δ (u, 1) - (δ : ℂ) =
          (h : ℂ) + lineDirection * (u : ℂ) := by rw [hmap]; push_cast; ring
      change -lineDirection *
        (saddleGaussian m δ (VariableWidthCauchy.vMap h δ (u, 1)) *
          W (VariableWidthCauchy.vMap h δ (u, 1))) = _
      rw [saddleGaussian, hdispl]
      rw [hmap]
      dsimp [top, fixedGaussianShiftIntegrand]
      congr 2
      push_cast
      ring
    calc
      _ = ∫ u : ℝ in -R..R, -lineDirection * top u :=
        intervalIntegral.integral_congr fun u _ => hpoint u
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hbottomEq (R : ℝ) :
      (∫ u : ℝ in -R..R,
        VariableWidthCauchy.vG h δ F (u, 0)) =
        -lineDirection * (∫ u : ℝ in -R..R, bottom u) := by
    have hpoint (u : ℝ) : VariableWidthCauchy.vG h δ F (u, 0) =
        -lineDirection * bottom u := by
      have hmap : VariableWidthCauchy.vMap h δ (u, 0) =
          (δ : ℂ) + lineDirection * (u : ℂ) := by
        dsimp [VariableWidthCauchy.vMap]
        push_cast
        ring
      have hdispl : VariableWidthCauchy.vMap h δ (u, 0) - (δ : ℂ) =
          lineDirection * (u : ℂ) := by rw [hmap]; ring
      change -lineDirection *
        (saddleGaussian m δ (VariableWidthCauchy.vMap h δ (u, 0)) *
          W (VariableWidthCauchy.vMap h δ (u, 0))) = _
      rw [saddleGaussian, hdispl, hmap]
      dsimp [bottom, lineGaussian]
    calc
      _ = ∫ u : ℝ in -R..R, -lineDirection * bottom u :=
        intervalIntegral.integral_congr fun u _ => hpoint u
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have htopLim : Tendsto
      (fun R : ℝ => ∫ u : ℝ in -R..R,
        VariableWidthCauchy.vG h δ F (u, 1)) atTop
      (nhds (-lineDirection * ∫ u : ℝ, top u)) := by
    have h := intervalIntegral_tendsto_integral htopInt
      tendsto_neg_atTop_atBot tendsto_id
    have hmul := h.const_mul (-lineDirection)
    apply hmul.congr'
    filter_upwards with R
    exact (htopEq R).symm
  have hbottomLim : Tendsto
      (fun R : ℝ => ∫ u : ℝ in -R..R,
        VariableWidthCauchy.vG h δ F (u, 0)) atTop
      (nhds (-lineDirection * ∫ u : ℝ, bottom u)) := by
    have h := intervalIntegral_tendsto_integral hbottomInt
      tendsto_neg_atTop_atBot tendsto_id
    have hmul := h.const_mul (-lineDirection)
    apply hmul.congr'
    filter_upwards with R
    exact (hbottomEq R).symm
  have hrightLim : Tendsto
      (fun R : ℝ => VariableWidthCauchy.variableSideIntegral m χ δ h R)
      atTop (nhds 0) :=
    VariableWidthCauchy.variableSideIntegral_tendsto_zero m hm χ δ h hshift
  have hleftLim : Tendsto
      (fun R : ℝ => VariableWidthCauchy.variableSideIntegral m χ δ h (-R))
      atTop (nhds 0) := by
    exact VariableWidthCauchy.variableSideIntegral_tendsto_zero_neg
      m hm χ δ h hshift
  have hrightEq (R : ℝ) :
      (∫ θ : ℝ in 0..1, VariableWidthCauchy.vF h δ F (R, θ)) =
        VariableWidthCauchy.variableSideIntegral m χ δ h R := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    simp [VariableWidthCauchy.vF, VariableWidthCauchy.variableSideIntegrand,
      VariableWidthCauchy.vMap, F, W] <;> ring
  have hleftEq (R : ℝ) :
      (∫ θ : ℝ in 0..1, VariableWidthCauchy.vF h δ F (-R, θ)) =
        VariableWidthCauchy.variableSideIntegral m χ δ h (-R) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    simp [VariableWidthCauchy.vF, VariableWidthCauchy.variableSideIntegrand,
      VariableWidthCauchy.vMap, F, W] <;> ring
  have hboundary : ∀ R : ℝ,
      ((∫ u : ℝ in -R..R, VariableWidthCauchy.vG h δ F (u, 1)) -
          ∫ u : ℝ in -R..R, VariableWidthCauchy.vG h δ F (u, 0)) +
        (∫ θ : ℝ in 0..1, VariableWidthCauchy.vF h δ F (R, θ)) -
          ∫ θ : ℝ in 0..1, VariableWidthCauchy.vF h δ F (-R, θ) = 0 := by
    intro R
    apply VariableWidthCauchy.localParallelogramBoundary_eq_zero h δ R F
    intro x hx
    exact hF x hx.2.1 hx.2.2
  have hboundaryLim : Filter.Tendsto
      (fun R : ℝ =>
        ((∫ u : ℝ in -R..R, VariableWidthCauchy.vG h δ F (u, 1)) -
            (∫ u : ℝ in -R..R, VariableWidthCauchy.vG h δ F (u, 0))) +
          (∫ θ : ℝ in 0..1, VariableWidthCauchy.vF h δ F (R, θ)) -
            (∫ θ : ℝ in 0..1, VariableWidthCauchy.vF h δ F (-R, θ))) atTop
      (nhds ((-lineDirection * ∫ u : ℝ, top u) -
        (-lineDirection * ∫ u : ℝ, bottom u))) := by
    have hrightLim' : Tendsto
        (fun R : ℝ => ∫ θ : ℝ in 0..1,
          VariableWidthCauchy.vF h δ F (R, θ)) atTop (nhds 0) := by
      apply hrightLim.congr'
      filter_upwards with R
      exact (hrightEq R).symm
    have hleftLim' : Tendsto
        (fun R : ℝ => ∫ θ : ℝ in 0..1,
          VariableWidthCauchy.vF h δ F (-R, θ)) atTop (nhds 0) := by
      apply hleftLim.congr'
      filter_upwards with R
      exact (hleftEq R).symm
    convert ((htopLim.sub hbottomLim).add hrightLim').sub hleftLim' using 1 <;>
      ext R <;> abel_nf
  have hzero : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (nhds 0) := tendsto_const_nhds
  have hzero' : Filter.Tendsto
      (fun R : ℝ =>
        ((∫ u : ℝ in -R..R, VariableWidthCauchy.vG h δ F (u, 1)) -
            (∫ u : ℝ in -R..R, VariableWidthCauchy.vG h δ F (u, 0))) +
          (∫ θ : ℝ in 0..1, VariableWidthCauchy.vF h δ F (R, θ)) -
            (∫ θ : ℝ in 0..1, VariableWidthCauchy.vF h δ F (-R, θ))) atTop (nhds 0) := by
    apply hzero.congr'
    filter_upwards with R
    exact (hboundary R).symm
  have hlimit0 := tendsto_nhds_unique hboundaryLim hzero'
  have hlineEq : -lineDirection * (∫ u : ℝ, top u) =
      -lineDirection * (∫ u : ℝ, bottom u) := by
    exact sub_eq_zero.mp hlimit0
  have hdir : lineDirection ≠ 0 := by
    unfold lineDirection
    exact Complex.exp_ne_zero _
  have hintergrals : (∫ u : ℝ, top u) = ∫ u : ℝ, bottom u := by
    exact (mul_left_cancel₀ (neg_ne_zero.mpr hdir) hlineEq)
  unfold fixedGaussianShiftContour contourJ
  change -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
      (∫ u : ℝ, top u) =
    -(lineDirection / (2 * (Real.pi : ℂ) * Complex.I)) *
      (∫ u : ℝ, bottom u)
  rw [hintergrals]

/-- The left-hand limit of the unregularized contour at the upper endpoint
of a branch is the integral on that branch's fixed midpoint line. -/
theorem contourJ_left_limit_at_branch_endpoint
    (m M : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) :
    Tendsto (fun δ : ℝ => contourJ m (cotangentKernel m χ) (δ : ℂ))
      (𝓝[<] ((M : ℝ) + 1))
      (𝓝 (fixedGaussianShiftContour m (cotangentKernel m χ)
        (((M : ℝ) + 1 : ℂ)) (((M : ℝ) + 1 / 2) - ((M : ℝ) + 1)))) := by
  let d : ℝ := (M : ℝ) + 1
  let c : ℝ := (M : ℝ) + 1 / 2
  have hcont := midpointContour_continuousAt m M hm χ d (by
    dsimp [c, d]
    norm_num)
  have hfilter : 𝓝[<] d ≤ 𝓝 d := nhdsWithin_le_nhds
  have hcontlim := hcont.tendsto.mono_left hfilter
  have hgtBase : ∀ᶠ δ : ℝ in 𝓝 d, (M : ℝ) < δ := by
    have hd : (M : ℝ) < d := by simpa [d] using lt_add_one (M : ℝ)
    exact isOpen_Ioi.mem_nhds hd
  have hgt : ∀ᶠ δ : ℝ in 𝓝[<] d, (M : ℝ) < δ :=
    hgtBase.filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ δ : ℝ in 𝓝[<] d, δ < d := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hδ
  have hbranch : ∀ᶠ δ : ℝ in 𝓝[<] d,
      (M : ℝ) < δ ∧ δ < (M : ℝ) + 1 := by
    filter_upwards [hgt, hlt] with δ hδ₀ hδ₁
    exact ⟨hδ₀, by simpa [d] using hδ₁⟩
  have hEq : (fun δ : ℝ => contourJ m (cotangentKernel m χ) (δ : ℂ)) =ᶠ[𝓝[<] d]
      (fun δ : ℝ => fixedGaussianShiftContour m (cotangentKernel m χ)
        (δ : ℂ) (c - δ)) := by
    filter_upwards [hbranch] with δ hδ
    exact (midpointContour_eq_contourJ_on_branch m M hm χ δ hδ.1
      (by simpa [d] using hδ.2)).symm
  simpa [d, c] using Tendsto.congr' hEq.symm hcontlim

/-- The right-hand limit at the lower endpoint is obtained from the branch
to its right, again by its fixed midpoint contour. -/
theorem contourJ_right_limit_at_branch_endpoint
    (m M : ℕ) (hm : 0 < m) (χ : ℕ → ℂ) :
    Tendsto (fun δ : ℝ => contourJ m (cotangentKernel m χ) (δ : ℂ))
      (𝓝[>] (M : ℝ))
      (𝓝 (fixedGaussianShiftContour m (cotangentKernel m χ)
        ((M : ℂ)) ((M : ℝ) + 1 / 2 - (M : ℝ)))) := by
  let d : ℝ := M
  let c : ℝ := (M : ℝ) + 1 / 2
  have hcont := midpointContour_continuousAt m M hm χ d (by
    dsimp [c, d]
    norm_num)
  have hfilter : 𝓝[>] d ≤ 𝓝 d := nhdsWithin_le_nhds
  have hcontlim := hcont.tendsto.mono_left hfilter
  have hgt : ∀ᶠ δ : ℝ in 𝓝[>] d, d < δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hδ
  have hltBase : ∀ᶠ δ : ℝ in 𝓝 d, δ < (M : ℝ) + 1 := by
    have hd : d < (M : ℝ) + 1 := by simpa [d] using lt_add_one (M : ℝ)
    exact isOpen_Iio.mem_nhds hd
  have hlt : ∀ᶠ δ : ℝ in 𝓝[>] d, δ < (M : ℝ) + 1 :=
    hltBase.filter_mono nhdsWithin_le_nhds
  have hbranch : ∀ᶠ δ : ℝ in 𝓝[>] d,
      (M : ℝ) < δ ∧ δ < (M : ℝ) + 1 := by
    filter_upwards [hgt, hlt] with δ hδ₀ hδ₁
    exact ⟨by simpa [d] using hδ₀, hδ₁⟩
  have hEq : (fun δ : ℝ => contourJ m (cotangentKernel m χ) (δ : ℂ)) =ᶠ[𝓝[>] d]
      (fun δ : ℝ => fixedGaussianShiftContour m (cotangentKernel m χ)
        (δ : ℂ) (c - δ)) := by
    filter_upwards [hbranch] with δ hδ
    exact (midpointContour_eq_contourJ_on_branch m M hm χ δ hδ.1 hδ.2).symm
  simpa [d, c] using Tendsto.congr' hEq.symm hcontlim

end DirichletHeat.C0.FixedBranchContour

end
