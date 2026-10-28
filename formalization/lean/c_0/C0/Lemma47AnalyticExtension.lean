import C0.Lemma47Normalization
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Analytic extension at the saddle point in Lemma 4.7

The logarithmic remainder is factored by its first three powers using the
convergent Taylor series of `log (1 + w)`. This gives an analytic expression
for the regularized exponent at `τ = 0`, with no analytic extension supplied
as a hypothesis.
-/

set_option autoImplicit false

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace DirichletHeat.C0.Lemma47AnalyticExtension

/-- Coefficients of the Taylor series of `log (1 + w)` at zero. -/
def logCoeff (n : ℕ) : ℂ := -(-1 : ℂ) ^ n / (n : ℂ)

/-- The tail of the logarithmic Taylor series after its quadratic terms. -/
def tailCoeff (n : ℕ) : ℂ := logCoeff (n + 3)

/-- The scalar power series for the logarithmic Taylor tail. -/
def tailSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ tailCoeff

/-- The analytic function represented by the tail series on its convergence disk. -/
def tailFunction : ℂ → ℂ := tailSeries.sum

private theorem tailCoeff_norm_le_one (n : ℕ) : ‖tailCoeff n‖ ≤ 1 := by
  have hn : (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 3 by omega)
  have hpos : 0 < ((n + 3 : ℕ) : ℝ) := by positivity
  rw [tailCoeff, logCoeff]
  simp only [norm_div, norm_neg, norm_pow, norm_one, one_pow, norm_natCast]
  exact (div_le_one₀ hpos).2 hn

private theorem tailSeries_radius_ge_one : (1 : ENNReal) ≤ tailSeries.radius := by
  apply FormalMultilinearSeries.le_radius_of_bound (p := tailSeries) 1 (r := 1)
  intro n
  rw [tailSeries, FormalMultilinearSeries.ofScalars_norm]
  simpa using tailCoeff_norm_le_one n

private theorem tailSeries_hasFPowerSeriesAt :
    HasFPowerSeriesAt tailFunction tailSeries 0 := by
  refine ⟨tailSeries.radius, ?_⟩
  simpa [tailFunction] using
    tailSeries.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) tailSeries_radius_ge_one)

/-- On the unit disk, the logarithmic remainder after degree two is `w^3`
times the analytic tail series. -/
theorem log_remainder_eq_cube_mul_tail {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.log (1 + w) - w + w ^ 2 / 2 = w ^ 3 * tailFunction w := by
  have hlog : HasSum (fun n : ℕ => logCoeff n * w ^ n) (Complex.log (1 + w)) := by
    have h := Complex.hasSum_taylorSeries_log hw
    convert h using 1 with n
    simp [logCoeff, pow_succ, div_eq_mul_inv, mul_left_comm, mul_comm]
  have hsplit := hlog.summable.sum_add_tsum_nat_add 3
  have htail : HasSum (fun n : ℕ => tailCoeff n * w ^ n) (tailFunction w) := by
    have hball : w ∈ Metric.eball (0 : ℂ) tailSeries.radius := by
      have hr : (1 : ENNReal) ≤ tailSeries.radius := tailSeries_radius_ge_one
      rw [Metric.mem_eball, edist_eq_enorm_sub]
      simp only [sub_zero]
      have hw' : (‖w‖₊ : ENNReal) < (1 : ENNReal) := by exact_mod_cast hw
      exact hw'.trans_le hr
    have hseries : HasFPowerSeriesOnBall tailFunction tailSeries 0 tailSeries.radius := by
      simpa [tailFunction] using tailSeries.hasFPowerSeriesOnBall
        (lt_of_lt_of_le (by norm_num) tailSeries_radius_ge_one)
    have h := hseries.hasSum hball
    simpa [tailSeries, tailFunction, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, add_zero, mul_comm] using h
  have hscaled := htail.const_smul (w ^ 3)
  have htail_eq : (∑' n : ℕ, logCoeff (n + 3) * w ^ (n + 3)) =
      w ^ 3 * tailFunction w := by
    calc
      _ = ∑' n : ℕ, w ^ 3 * (tailCoeff n * w ^ n) := by
        apply tsum_congr
        intro n
        simp [tailCoeff, pow_add, mul_assoc, mul_left_comm, mul_comm]
      _ = w ^ 3 * ∑' n : ℕ, tailCoeff n * w ^ n := by rw [← tsum_mul_left]
      _ = w ^ 3 * tailFunction w := by rw [htail.tsum_eq]
  have hfirst : (∑ i ∈ Finset.range 3, logCoeff i * w ^ i) = w - w ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, logCoeff]
    ring_nf
  have hbase : Complex.log (1 + w) =
      (w - w ^ 2 / 2) + w ^ 3 * tailFunction w := by
    calc
    Complex.log (1 + w) = ∑' n : ℕ, logCoeff n * w ^ n := hlog.tsum_eq.symm
    _ = (∑ i ∈ Finset.range 3, logCoeff i * w ^ i) +
        ∑' n : ℕ, logCoeff (n + 3) * w ^ (n + 3) := hsplit.symm
    _ = (w - w ^ 2 / 2) + w ^ 3 * tailFunction w := by rw [hfirst, htail_eq]
  rw [hbase]
  ring

/-- A regularized expression for the exponent in Lemma 4.7, in which the
apparent factor `τ⁻²` has been cancelled against the cubic logarithmic tail. -/
def analyticExponent (m : ℕ) (σ τ z : ℂ) : ℂ :=
  -σ * Complex.log (1 + DirichletHeat.C0.Lemma47Normalization.logIncrement z τ)
    - (Complex.I / (8 * (m : ℂ))) *
      (2 * Complex.I * z) ^ 3 * τ *
        tailFunction (DirichletHeat.C0.Lemma47Normalization.logIncrement z τ)

private theorem analyticExponent_eq_regularizedExponent
    (m : ℕ) (hm : 0 < m) (σ τ z : ℂ)
    (hτ : ‖DirichletHeat.C0.Lemma47Normalization.logIncrement z τ‖ < 1) :
    analyticExponent m σ τ z =
      DirichletHeat.C0.Lemma47Normalization.regularizedExponent m σ τ z := by
  by_cases hτ0 : τ = 0
  · subst τ
    simp [analyticExponent,
      DirichletHeat.C0.Lemma47Normalization.regularizedExponent,
      DirichletHeat.C0.Lemma47Normalization.logIncrement,
      tailFunction]
  · have hrem := log_remainder_eq_cube_mul_tail (w :=
        DirichletHeat.C0.Lemma47Normalization.logIncrement z τ) hτ
    have hfactor : (2 * Complex.I * τ * z) ^ 3 =
        (2 * Complex.I * z) ^ 3 * τ ^ 3 := by ring
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hrem' : Complex.log (1 + (2 * Complex.I * τ * z)) -
        (2 * Complex.I * τ * z) + (2 * Complex.I * τ * z) ^ 2 / 2 =
        (2 * Complex.I * τ * z) ^ 3 * tailFunction (2 * Complex.I * τ * z) := by
      simpa [DirichletHeat.C0.Lemma47Normalization.logIncrement] using hrem
    rw [analyticExponent,
      DirichletHeat.C0.Lemma47Normalization.regularizedExponent,
      DirichletHeat.C0.Lemma47Normalization.logIncrement,
      hrem', hfactor]
    field_simp [hτ0, hmC]

/-- The exponent from Lemma 4.7, with its removable value at zero, is analytic
at `τ = 0`. The proof constructs the extension from the logarithm's Taylor
series instead of assuming an analytic extension. -/
theorem regularizedExponent_analyticAt_zero
    (m : ℕ) (hm : 0 < m) (σ z : ℂ) :
    AnalyticAt ℂ
      (fun τ => DirichletHeat.C0.Lemma47Normalization.regularizedExponent m σ τ z) 0 := by
  have hlin : AnalyticAt ℂ
      (fun τ : ℂ => DirichletHeat.C0.Lemma47Normalization.logIncrement z τ) 0 := by
    unfold DirichletHeat.C0.Lemma47Normalization.logIncrement
    fun_prop
  have harg : AnalyticAt ℂ
      (fun τ : ℂ => 1 + DirichletHeat.C0.Lemma47Normalization.logIncrement z τ) 0 :=
    analyticAt_const.add hlin
  have hlog : AnalyticAt ℂ
      (fun τ : ℂ => Complex.log
        (1 + DirichletHeat.C0.Lemma47Normalization.logIncrement z τ)) 0 :=
    harg.clog (by simp [Complex.slitPlane,
      DirichletHeat.C0.Lemma47Normalization.logIncrement])
  have htail : AnalyticAt ℂ
      (fun τ : ℂ => tailFunction
        (DirichletHeat.C0.Lemma47Normalization.logIncrement z τ)) 0 := by
    have hlin0 : DirichletHeat.C0.Lemma47Normalization.logIncrement z 0 = 0 := by
      simp [DirichletHeat.C0.Lemma47Normalization.logIncrement]
    have htail0 : AnalyticAt ℂ tailFunction
        (DirichletHeat.C0.Lemma47Normalization.logIncrement z 0) := by
      rw [hlin0]
      exact tailSeries_hasFPowerSeriesAt.analyticAt
    simpa [Function.comp_def] using htail0.comp hlin
  have hid : AnalyticAt ℂ (fun τ : ℂ => τ) 0 := by fun_prop
  have hprod : AnalyticAt ℂ
      (fun τ : ℂ => τ * tailFunction
        (DirichletHeat.C0.Lemma47Normalization.logIncrement z τ)) 0 :=
    hid.mul htail
  have hexp : AnalyticAt ℂ (analyticExponent m σ · z) 0 := by
    convert (hlog.const_smul (c := -σ)).sub
      (hprod.const_smul
        (c := (Complex.I / (8 * (m : ℂ))) * (2 * Complex.I * z) ^ 3)) using 1
    ext τ
    simp [analyticExponent, smul_eq_mul]
    ring_nf
  have hlocal : ∀ᶠ τ : ℂ in 𝓝 0,
      ‖DirichletHeat.C0.Lemma47Normalization.logIncrement z τ‖ < 1 := by
    have hlim : Tendsto
        (fun τ : ℂ => DirichletHeat.C0.Lemma47Normalization.logIncrement z τ)
        (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt
          (fun τ : ℂ => DirichletHeat.C0.Lemma47Normalization.logIncrement z τ) 0 := by
        unfold DirichletHeat.C0.Lemma47Normalization.logIncrement
        fun_prop
      simpa [DirichletHeat.C0.Lemma47Normalization.logIncrement] using hcont.tendsto
    filter_upwards [hlim.eventually
      (Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num))] with τ hτ
    simpa only [Metric.mem_ball, dist_zero_right] using hτ
  have heq : (fun τ : ℂ =>
      DirichletHeat.C0.Lemma47Normalization.regularizedExponent m σ τ z) =ᶠ[𝓝 0]
      (fun τ => analyticExponent m σ τ z) := by
    filter_upwards [hlocal] with τ hτ
    exact (analyticExponent_eq_regularizedExponent m hm σ τ z hτ).symm
  rw [← analyticWithinAt_univ] at hexp ⊢
  apply hexp.congr_of_eventuallyEq
  · simpa [nhdsWithin_univ] using heq
  · exact (analyticExponent_eq_regularizedExponent m hm σ 0 z (by simp [DirichletHeat.C0.Lemma47Normalization.logIncrement])).symm

/-- The exponent's Taylor constant is zero. -/
theorem regularizedExponent_at_zero_eq_zero
    (m : ℕ) (σ z : ℂ) :
    DirichletHeat.C0.Lemma47Normalization.regularizedExponent m σ 0 z = 0 := by
  simp [DirichletHeat.C0.Lemma47Normalization.regularizedExponent,
    DirichletHeat.C0.Lemma47Normalization.logIncrement]

/-- The regularized heat factor is analytic at the removable saddle point. -/
theorem regularizedG_analyticAt_zero
    (m : ℕ) (hm : 0 < m) (σ z : ℂ) :
    AnalyticAt ℂ
      (fun τ => DirichletHeat.C0.Lemma47Normalization.regularizedG m σ τ z) 0 := by
  have h := (regularizedExponent_analyticAt_zero m hm σ z).cexp
  simpa [DirichletHeat.C0.Lemma47Normalization.regularizedG,
    Function.comp_def] using h

/-- Consequently the Taylor constant of the regularized saddle-point factor
is one, in the precise sense that every local power-series expansion has
constant coefficient one. -/
theorem regularizedG_constant_coefficient_one
    (m : ℕ) (σ z : ℂ)
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt
      (fun τ : ℂ => DirichletHeat.C0.Lemma47Normalization.regularizedG m σ τ z) p 0) :
    p.coeff 0 = 1 := by
  have hzero : DirichletHeat.C0.Lemma47Normalization.regularizedG m σ 0 z = 1 :=
    DirichletHeat.C0.Lemma47Normalization.regularizedG_at_zero m σ z
  have h := hp.coeff_zero (fun _ : Fin 0 => (0 : ℂ))
  simpa [hzero] using h

/-- The local Taylor expansion exists, and its constant coefficient is one.
This is the formal counterpart of `P_0(z)=1` in Lemma 4.7. -/
theorem regularizedG_hasFPowerSeriesAt_zero
    (m : ℕ) (hm : 0 < m) (σ z : ℂ) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      HasFPowerSeriesAt
        (fun τ : ℂ => DirichletHeat.C0.Lemma47Normalization.regularizedG m σ τ z)
        p 0 ∧ p.coeff 0 = 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n =>
    iteratedDeriv n
      (fun τ : ℂ => DirichletHeat.C0.Lemma47Normalization.regularizedG m σ τ z) 0
      / (n.factorial : ℂ))
  have hp : HasFPowerSeriesAt
      (fun τ : ℂ => DirichletHeat.C0.Lemma47Normalization.regularizedG m σ τ z)
      p 0 := by
    simpa [p] using (regularizedG_analyticAt_zero m hm σ z).hasFPowerSeriesAt
  exact ⟨p, hp, regularizedG_constant_coefficient_one m σ z hp⟩

#print axioms log_remainder_eq_cube_mul_tail
#print axioms regularizedExponent_analyticAt_zero
#print axioms regularizedG_analyticAt_zero
#print axioms regularizedG_constant_coefficient_one
#print axioms regularizedG_hasFPowerSeriesAt_zero

end DirichletHeat.C0.Lemma47AnalyticExtension

end
