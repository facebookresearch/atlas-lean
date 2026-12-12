/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import MathlibExt.Probability.Statistics.WaldInequalities
public import Mathlib.Probability.Process.Stopping
import MathlibExt.Probability.MarkovChain.RandomTargetLemma
import MathlibExt.Probability.MarkovChainFunctionCK
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive scheduling of two reversible walks until collision

Both tokens use the same finite irreducible reversible kernel. Only one moves per tick.
It may be chosen using the whole observed history, but its transition law must still be
the original row conditional on that history. Thus
the position pair need not be a time-homogeneous Markov chain. The motion after the first
meeting is irrelevant, and self-loops still cost one move.

Centering the one-walk hitting table by its stationary-start column means makes it
symmetric and gives it expected decrement one for either legal move. Stopping at a finite
horizon first proves summable survival probabilities; only then do we pass to the first
meeting, obtaining the expected time and its dependence on the meeting vertex.

Sources: D. Coppersmith, P. Tetali and P. Winkler, *Collisions among random walks on a
graph* (1993) (not read; unverified);
D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on
Graphs*, 2014 recompilation, §3.1.1, Proposition 3.3, pp. 60–61; D. A. Levin and Y.
Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
§10.3, Lemma 10.12, p. 133. The forward/reverse game in Aldous and Fill specializes here
to a single reversible kernel for both tokens.
-/

noncomputable section
namespace MathlibExt.Probability.WalkMeeting
open MeasureTheory ProbabilityTheory Finset Filter
open StochasticMatrix
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open scoped ENNReal Topology

variable {M : ℕ} (P : StochasticMatrix M)
local notation "V" => Fin (M + 1)
local notation "law[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
local notation "τ[" a "]" => hittingAfter (fun j (w : ℕ → V) ↦ w j) ({a} : Set V) 0

/-- **Single-walk mean first passage time.** The expected time to reach $y$ starting
from $x$, using the canonical path law and counting time zero. The real-valued mean is
used below only for irreducible finite walks, for which it is finite.

Source: D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*,
2002 monograph, 2014 recompilation,
[§3.1.1, pp. 60–61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=60). -/
@[expose] public def hit (x y : V) : ℝ := (∫⁻ w, ENat.toENNReal (τ[y] w) ∂law[P, x]).toReal

/-- **Stationary-start mean to a target.** Average over the starting state, keeping
$y$ fixed. This differs from drawing a random target from stationarity.

Source: Aldous and Fill,
[Proposition 3.3, p. 60](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=60). -/
@[expose] public def targetMean (d : Distribution M) (y : V) := ∑ i, d.val i * hit P i y

variable (irr : P.IsIrreducible) (d : Distribution M) (bal : P.DetailedBalance d)
include irr in
private lemma hits (y x : V) : ∀ᵐ w ∂law[P, x], τ[y] w < ⊤ := by
  apply ae_hittingAfter_lt_top; intro z _
  obtain ⟨n, _, hn⟩ := irr z y
  have e := measureReal_eval_eq_matPow P n z y
  have pos : 0 < law[P, z] {w | w n = y} := by
    by_contra! h; rw [nonpos_iff_eq_zero.mp h, ENNReal.toReal_zero] at e; linarith
  exact pos.trans_le (measure_mono fun w hw ↦ (hittingAfter_coord_lt_top_iff {y} w).mpr ⟨n, hw⟩)

include irr in
/-- **First-step characterization of the hitting means.** For each target the canonical
mean vanishes there, is finite, and is the unique real solution of the unit-cost first-step
equations away from it. In particular, candidate hitting tables can be checked without
computing a path integral.

Source: finite-chain first-step equations as used in Aldous and Fill,
[§3.1.1, (3.8)–(3.9), p. 61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=61). -/
public theorem hit_equations (y : V) : hit P y y = 0 ∧
    (∀ x, (∫⁻ w, ENat.toENNReal (τ[y] w) ∂law[P, x]) < ⊤) ∧ ∀ f : V → ℝ,
      (f y = 0 ∧ ∀ x ≠ y, f x = 1+∑ z, P.prob x z * f z) ↔ f = fun x ↦ hit P x y := by
  have h := lintegral_hittingAfter_unique P {y} (hits P irr y)
  refine ⟨h.2.2.1 y rfl, h.1,
    fun f ↦ ⟨fun ⟨hy, off⟩ ↦ h.2.2.2 _ off (fun b hb ↦ (show b = y from hb) ▸ hy), ?_⟩⟩
  rintro rfl; exact ⟨h.2.2.1 y rfl, h.2.1⟩

private abbrev residual (u : V → ℝ) (i : V) := u i-∑ j, P.prob i j * u j
include bal in
private lemma symmetric (f g : V → ℝ) :
    ∑ i, d.val i * f i * residual P g i = ∑ i, d.val i * g i * residual P f i := by
  have cross : ∑ i, ∑ j, d.val i * f i * (P.prob i j * g j) =
      ∑ i, ∑ j, d.val i * g i * (P.prob i j * f j) := by
    rw [sum_comm]; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
    calc
      _ = d.val i * P.prob i j * (f i * g j) := by ring
      _ = _ := by rw [bal]; ring
  simp only [residual, mul_sub, Finset.mul_sum, sum_sub_distrib, cross]
  congr 1; apply sum_congr rfl; intro i _; ring
include bal in
private lemma centered (g : V → ℝ) : ∑ i, d.val i * residual P g i = 0 := by
  have h := symmetric P d bal (fun _ ↦ 1) g
  simpa [residual, P.row_sum] using h
include irr bal in
private lemma green (f : V → ℝ) (y : V) :
    ∑ i, d.val i * f i * residual P (fun a ↦ hit P a y) i = (∑ i, d.val i * f i) - f y := by
  let D i := residual P (fun a ↦ hit P a y) i
  let c := 1 - D y
  have off := ((hit_equations P irr y).2.2 _).mpr rfl
  have eq i : D i = 1 - (if i = y then c else 0) := by
    by_cases h : i = y
    · subst i; simp [c]
    · simp only [h, ite_false, sub_zero]; dsimp [D, residual]; linarith only [off.2 i h]
  have stat : ∑ i, d.val i * D i = 0 := centered P d bal _
  simp_rw [eq, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib] at stat
  simp only [d.sum_one, sum_ite_eq', mem_univ, ite_true] at stat
  change ∑ i, d.val i * f i * D i = _
  simp_rw [eq, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true]
  have h : d.val y * c = 1 := by linarith only [stat]
  rw [mul_right_comm (d.val y) (f y) c, h, one_mul]

include irr bal in
/-- **Hitting-time antisymmetry is a difference of target means.** For reversible $P$,
$H(x,y)-H(y,x)=m(y)-m(x)$ where $m(y)$ is the stationary-start mean to $y$. Hence
the sums around a triangle agree in either direction, and a state maximizing $m$ is a
hidden vertex: it takes no longer to reach any state from it than the other way around.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed.,
[§10.3, Lemma 10.12, p. 133](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=149)
for the cycle identity; Aldous and Fill, §3.1.1, (3.8)–(3.10) for the centered form. -/
public theorem hitting_symmetry (x y : V) :
    hit P x y - targetMean P d y = hit P y x - targetMean P d x := by
  have h := symmetric P d bal (fun i ↦ hit P i x) (fun i ↦ hit P i y)
  rw [green P irr d bal, green P irr d bal] at h; unfold targetMean; linarith only [h]

include irr bal in
/-- **Reversal of a hitting-time tour.** For any list of successive targets specified by
$v_0,\ldots,v_n$, the forward sum of one-walk mean passage times minus the reverse sum
is $m(v_n)-m(v_0)$. In particular reversing a closed tour does not change its expected
cost. This is a statement about means, not pathwise reversal of first visits.

Source: Levin and Peres,
§10.3, [Lemma 10.12 and Remark 10.14](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=149)
for closed tours; the open-tour boundary term follows by telescoping. -/
public theorem tour_difference (v : ℕ → V) (n : ℕ) :
    (∑ i ∈ range n, (hit P (v i) (v (i + 1)) - hit P (v (i + 1)) (v i))) =
      targetMean P d (v n) - targetMean P d (v 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]; linarith only [hitting_symmetry P irr d bal (v n) (v (n + 1))]

include irr bal in
/-- **A hidden vertex for the two-token walk.** Some vertex $z$ satisfies
$H(z,x)\le H(x,z)$ for every $x$, and maximizes the stationary-start mean among all
targets. This conclusion allows periodic reversible walks.

Source: D. Coppersmith, P. Tetali and P. Winkler, *Collisions among random walks on a graph*,
SIAM J. Discrete Math. 6 (1993), 363–374 (not read; unverified). Not stated in Aldous and Fill,
[Proposition 3.3 and remarks](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=60);
proved here from the cycle identity of Levin and Peres, §10.3, Lemma 10.12. -/
public theorem exists_hidden :
    ∃ z : V, ∀ x, targetMean P d x ≤ targetMean P d z ∧ hit P z x ≤ hit P x z := by
  obtain ⟨z, _, maxi⟩ := exists_max_image univ (targetMean P d) univ_nonempty
  exact ⟨z, fun x ↦ ⟨maxi x (mem_univ x),
      by linarith [hitting_symmetry P irr d bal x z, maxi x (mem_univ x)]⟩⟩

private abbrev pot (x y : V) := hit P x y - targetMean P d y
include irr bal in
private lemma loss {x y : V} (ne : x ≠ y) :
    (∑ z, P.prob x z * pot P d z y) = pot P d x y - 1 ∧
      (∑ z, P.prob y z * pot P d x z) = pot P d x y - 1 := by
  have one {a b : V} (n : a ≠ b) : ∑ z, P.prob a z * pot P d z b = pot P d a b - 1 := by
    simp only [pot, mul_sub, sum_sub_distrib, ← sum_mul, P.row_sum, one_mul]
    linarith only [(((hit_equations P irr b).2.2 _).mpr rfl).2 a n]
  refine ⟨one ne, ?_⟩
  calc
    _ = ∑ z, P.prob y z * pot P d z x :=
      sum_congr rfl fun z _ ↦ congrArg _ (hitting_symmetry P irr d bal x z)
    _ = pot P d y x - 1 := one (Ne.symm ne)
    _ = _ := by rw [show pot P d y x = _ from hitting_symmetry P irr d bal y x]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → Fin (M + 1) × Fin (M + 1)}

/-- **Time of the first collision.** This is the first entrance of the pair into the
diagonal, with time zero counted and value infinity if they never meet.

Source: Aldous and Fill,
[Cat-and-mouse game 2, p. 60](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=60). -/
@[expose] public def meeting (X : ℕ → Ω → V × V) : Ω → ℕ∞ :=
  hittingAfter X {s | s.1 = s.2} 0

/-- **Nonanticipating one-token schedule.** The position pair is adapted. Given the
information available at time $n$ before the first collision, a measurable probability
in $[0,1]$ chooses the first coordinate; otherwise the second moves. The chosen token
makes a fresh $P$ step and the other stays still, as specified by the conditional law
against every pair observable. The choice may use the entire past and extra randomness;
there is no condition on the motion after the collision.

Source: randomized strategy model for Aldous and Fill,
[§3.1.1, game 2, pp. 60–61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=60),
specialized to the same reversible walk for both tokens. -/
@[expose] public def Scheduled (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → V × V) : Prop :=
  Adapted ℱ X ∧ ∃ a : ℕ → Ω → unitInterval, (∀ n, Measurable[ℱ n] (a n)) ∧
    ∀ (n : ℕ) (g : V × V → ℝ), ∀ᵐ w ∂μ, (n : ℕ∞) < meeting X w →
      (μ[(fun v ↦ g (X (n + 1) v)) | ℱ n]) w =
        (a n w : ℝ) * (∑ z, P.prob (X n w).1 z * g (z, (X n w).2)) +
        (1 - (a n w : ℝ)) * (∑ z, P.prob (X n w).2 z * g ((X n w).1, z))

private lemma stop (ad : Adapted ℱ X) :
    IsStoppingTime ℱ (fun w ↦ (show WithTop ℕ from meeting X w)) :=
  ad.isStoppingTime_hittingAfter (Set.toFinite _).measurableSet

private lemma stopped_tel (g : V × V → ℝ) (ad : Adapted ℱ X) (start : V × V)
    (init : X 0 =ᵐ[μ] fun _ ↦ start)
    (drift : ∀ n : ℕ, ∀ᵐ w ∂μ, (n : ℕ∞) < meeting X w →
      (μ[(fun v ↦ g (X (n + 1) v)) | ℱ n]) w = g (X n w) - 1) :
    let T := fun w ↦ (show WithTop ℕ from meeting X w)
    let Y n w := g (X n w)
    ∀ n : ℕ, (∑ j ∈ range n, μ.real {w | (j : ℕ∞) < meeting X w}) +
      (∫ w, stoppedProcess Y T n w ∂μ) = g start := by
  intro T Y
  have adapted : StronglyAdapted ℱ Y :=
    fun n ↦ ((measurable_of_finite g).comp (ad n)).stronglyMeasurable
  have st := stop ad
  have sad := adapted.stoppedProcess_of_discrete st
  let B := ∑ z, ‖g z‖
  have bd (s : V × V) : ‖g s‖ ≤ B := single_le_sum (fun z _ ↦ norm_nonneg (g z)) (mem_univ s)
  have si n : Integrable (stoppedProcess Y T n) μ :=
    Integrable.of_bound ((sad n).mono (ℱ.le n)).aestronglyMeasurable B (ae_of_all _ fun _ ↦ bd _)
  have yi n : Integrable (Y n) μ :=
    Integrable.of_bound ((adapted n).mono (ℱ.le n)).aestronglyMeasurable B
      (ae_of_all _ fun _ ↦ bd _)
  intro n; induction n with
  | zero =>
    simp only [range_zero, sum_empty, zero_add]
    have eq : stoppedProcess Y T 0 =ᵐ[μ] fun _ ↦ g start := by
      filter_upwards [init] with w hw
      rw [stoppedProcess_eq_of_le (show (0 : WithTop ℕ) ≤ T w from bot_le)]
      exact congrArg g hw
    rw [integral_congr_ae eq]; simp
  | succ n ih =>
    let A := {w | (n : ℕ∞) < meeting X w}
    have past : MeasurableSet[ℱ n] A := by
      rw [show A = {w | T w ≤ (n : WithTop ℕ)}ᶜ by
        ext w; change ((n : WithTop ℕ) < T w) ↔ ¬ T w ≤ n; exact lt_iff_not_ge]
      exact (st n).compl
    have meas := ℱ.le n _ past
    have diff : stoppedProcess Y T (n + 1) - stoppedProcess Y T n =
        A.indicator (Y (n + 1) - Y n) := by
      funext w; by_cases alive : w ∈ A
      · have h : (n : WithTop ℕ) < T w := alive
        have hs : ((n + 1 : ℕ) : WithTop ℕ) ≤ T w := by cases eq : T w with
          | top => exact le_top
          | coe k =>
            rw [eq] at h; exact WithTop.coe_le_coe.mpr (show n + 1 ≤ k from WithTop.coe_lt_coe.mp h)
        rw [Set.indicator_of_mem alive, Pi.sub_apply,
          stoppedProcess_eq_of_le (u := Y) (i := n + 1) hs,
          stoppedProcess_eq_of_le (u := Y) (i := n) h.le]; rfl
      · have h : T w ≤ n := le_of_not_gt alive
        rw [Set.indicator_of_notMem alive, Pi.sub_apply,
          stoppedProcess_eq_of_ge (u := Y) (i := n) h,
          stoppedProcess_eq_of_ge (u := Y) (i := n + 1)
            (h.trans (WithTop.coe_le_coe.mpr n.le_succ)),
          sub_self]
    have step : (∫ w, stoppedProcess Y T (n + 1) w ∂μ) - (∫ w, stoppedProcess Y T n w ∂μ) =
        -μ.real A := by
      rw [← integral_sub (si _) (si _)]
      change (∫ w, (stoppedProcess Y T (n + 1) - stoppedProcess Y T n) w ∂μ) = _
      rw [diff, integral_indicator meas]; change (∫ w in A, Y (n + 1) w - Y n w ∂μ) = _
      rw [integral_sub (yi _).integrableOn (yi _).integrableOn,
        ← setIntegral_condExp (ℱ.le n) (yi (n + 1)) past]
      have eq : (∫ w in A, (μ[Y (n + 1) | ℱ n]) w ∂μ) = ∫ w in A, Y n w - 1 ∂μ :=
        setIntegral_congr_ae meas (drift n)
      rw [eq, integral_sub (yi _).integrableOn (integrable_const 1).integrableOn, setIntegral_const]
      simp
    rw [sum_range_succ]; change _ + μ.real A + _ = _; linarith only [ih, step]

/-- **Meeting-time identity.** For a finite irreducible reversible kernel, start from
$(x,y)$ and schedule either token from the observed past, with no foresight of its next
transition. The first meeting time $T$ is
finite almost surely and has finite mean. Writing $Z$ for the meeting vertex and $m$
for the stationary-start hitting mean, $\mathbb E T=H(x,y)-m(y)+\mathbb E m(Z)$.
Thus all dependence on the strategy enters through the final meeting location.

Source: Aldous and Fill,
Proposition 3.3,
[(3.8)–(3.11), pp. 60–61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=60),
for the reversible specialization of the forward/reverse game; D. Coppersmith, P. Tetali
and P. Winkler, *Collisions among random walks on a graph* (1993) (not read; unverified).
Almost-sure finiteness and the randomized nonanticipating schedules are not treated there and
are proved here. -/
public theorem meeting_identity (irr : P.IsIrreducible) (d : Distribution M)
    (bal : P.DetailedBalance d)
    (play : Scheduled P μ ℱ X) (x y : V) (init : X 0 =ᵐ[μ] fun _ ↦ (x, y)) :
    let T := fun w ↦ (show WithTop ℕ from meeting X w)
    let A := ∫⁻ w, ENat.toENNReal (meeting X w) ∂μ
    (∀ᵐ w ∂μ, meeting X w < ⊤) ∧ A < ⊤ ∧
      A.toReal = hit P x y - targetMean P d y + ∫ w, targetMean P d (stoppedValue X T w).1 ∂μ := by
  intro T A
  let f (s : V × V) := pot P d s.1 s.2
  let Y n w := f (X n w)
  let W := stoppedProcess Y T
  let B := ∑ s, ‖f s‖
  have bd (s : V × V) : ‖f s‖ ≤ B := single_le_sum (fun t _ ↦ norm_nonneg (f t)) (mem_univ _)
  obtain ⟨ad, a, _, move⟩ := play
  have st := stop ad
  let q (n : ℕ) := μ.real {w | (n : ℕ∞) < meeting X w}
  have tel : ∀ n : ℕ, (∑ j ∈ range n, q j) + (∫ w, W n w ∂μ) = f (x, y) := by
    apply stopped_tel f ad (x, y) init
    intro n; filter_upwards [move n f] with w hw; intro alive
    have nondiag : (X n w).1 ≠ (X n w).2 :=
      notMem_of_lt_hittingAfter (u := X) (s := {s | s.1 = s.2}) (n := 0)
        (show (n : WithTop ℕ) < T w from alive) (Nat.zero_le n)
    rw [hw alive]
    have l := loss P irr d bal nondiag; dsimp only [f]; rw [l.1, l.2]; ring
  have low (n) : -(∫ w, W n w ∂μ) ≤ B := by
    have bound := norm_integral_le_of_norm_le_const (μ := μ) (f := W n) (ae_of_all _ fun w ↦ bd _)
    simpa [Real.norm_eq_abs] using (neg_le_abs (∫ w, W n w ∂μ)).trans bound
  have sum : Summable q := summable_of_sum_range_le (fun _ ↦ measureReal_nonneg)
    (fun n ↦ by linarith only [tel n, low n] : ∀ n, (∑ j ∈ range n, q j) ≤ f (x, y) + B)
  have finite : ∀ᵐ w ∂μ, meeting X w < ⊤ := by
    have zero : μ.real {w | meeting X w = ⊤} = 0 := by
      apply le_antisymm _ measureReal_nonneg; apply ge_of_tendsto' sum.tendsto_atTop_zero; intro n
      apply measureReal_mono _ (measure_ne_top _ _); intro w hw; change (n : ℕ∞) < meeting X w
      rw [show meeting X w = ⊤ from hw]; exact ENat.natCast_lt_top _
    rw [ae_iff]; have eq : {w | ¬ meeting X w < ⊤} = {w | meeting X w = ⊤} := by ext; simp
    rw [eq, ← ofReal_measureReal (measure_ne_top μ _), zero]; simp
  have hwmeas (n : ℕ) : AEStronglyMeasurable (W n) μ := by
    have strong : StronglyAdapted ℱ Y :=
      fun k ↦ ((measurable_of_finite f).comp (ad k)).stronglyMeasurable
    exact ((strong.stoppedProcess_of_discrete st n).mono (ℱ.le n)).aestronglyMeasurable
  have lim : Tendsto (fun n ↦ ∫ w, W n w ∂μ)
      atTop (𝓝 (∫ w, -targetMean P d (stoppedValue X T w).1 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ B) hwmeas (integrable_const _)
      (fun n ↦ ae_of_all _ (fun w ↦ bd _))
    filter_upwards [finite] with w hw
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (show T w ≠ ⊤ from hw.ne)
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop k] with n hn
    have val : W n w = f (stoppedValue X T w) :=
      stoppedProcess_eq_of_ge (show T w ≤ n by rw [← hk]; exact WithTop.coe_le_coe.mpr hn)
    have diag : (stoppedValue X T w).1 = (stoppedValue X T w).2 :=
      hittingAfter_mem_set_of_ne_top (u := X) (s := {s | s.1 = s.2}) (n := 0)
        (show T w ≠ ⊤ from hw.ne)
    rw [val]; simp only [f, pot, diag, (hit_equations P irr _).1, zero_sub]
  have eq := tendsto_nhds_unique ((sum.tendsto_sum_tsum_nat.add lim).congr tel) tendsto_const_nhds
  rw [integral_neg] at eq
  have tails : A = ENNReal.ofReal (∑' i, q i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (f := q) (fun _ ↦ measureReal_nonneg) sum]
    calc
      _ = ∑' n : ℕ, μ {w | (n : ℕ∞) < meeting X w} := lintegral_enat_eq_tsum (T := T) μ (fun n ↦ by
        apply ℱ.le n
        rw [show {w | (n : WithTop ℕ) < T w} = {w | T w ≤ n}ᶜ
          by ext w; exact lt_iff_not_ge (a := (n : WithTop ℕ)) (b := T w)]
        exact (st n).compl)
      _ = _ := tsum_congr fun n ↦ (ofReal_measureReal (μ := μ) (s := {w | (n : ℕ∞) < meeting X w})
        (measure_ne_top _ _)).symm
  rw [tails, ENNReal.toReal_ofReal (tsum_nonneg (fun _ ↦ measureReal_nonneg))]
  refine ⟨finite, ENNReal.ofReal_lt_top, ?_⟩
  change (∑' i, q i) = f (x, y) + _; linarith only [eq]

private lemma collision_int (ad : Adapted ℱ X) (f : Fin (M + 1) → ℝ) :
    Integrable (fun w ↦ f (stoppedValue X (fun w ↦ (show WithTop ℕ from meeting X w)) w).1) μ := by
  have h := (measurable_stoppedValue ad.stronglyAdapted.isStronglyProgressive_of_discrete
    (stop ad)).mono (stop ad).measurableSpace_le le_rfl
  apply Integrable.of_bound
    ((measurable_of_finite f).comp (measurable_fst.comp h)).aestronglyMeasurable
    (∑ i, ‖f i‖)
  exact ae_of_all _ fun _ ↦ single_le_sum (fun i _ ↦ norm_nonneg (f i)) (mem_univ _)

/-- **Two-sided bound on the scheduler's effect.** For a finite irreducible reversible
kernel, if the stationary-start hitting means $m(z)$ lie between $l$ and $h$, every adapted
one-token schedule has mean meeting time
between $H(x,y)-m(y)+l$ and $H(x,y)-m(y)+h$. The mean is finite. In particular when all
$m(z)$ coincide the strategy has no effect on the mean, even if it uses the full past.

Source: Aldous and Fill,
[Proposition 3.3, pp. 60–61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=60),
reversible case of their forward/reverse cat-and-mouse game. -/
public theorem scheduler_bounds (irr : P.IsIrreducible) (d : Distribution M)
    (bal : P.DetailedBalance d)
    (play : Scheduled P μ ℱ X) (x y : V) (init : X 0 =ᵐ[μ] fun _ ↦ (x, y)) {l h : ℝ}
    (range : ∀ z, l ≤ targetMean P d z ∧ targetMean P d z ≤ h) :
    let A := ∫⁻ w, ENat.toENNReal (meeting X w) ∂μ
    A < ⊤ ∧ hit P x y - targetMean P d y + l ≤ A.toReal ∧
      A.toReal ≤ hit P x y - targetMean P d y + h := by
  intro A; have eq := meeting_identity P irr d bal play x y init
  refine ⟨eq.2.1, ?_⟩; rw [show A.toReal = _ from eq.2.2]
  have intg := collision_int (μ := μ) play.1 (targetMean P d)
  have lo := integral_mono (integrable_const (μ := μ) l) intg (fun w ↦ (range _).1)
  have hi := integral_mono intg (integrable_const (μ := μ) h) (fun w ↦ (range _).2)
  simp only [integral_const, probReal_univ, one_smul] at lo hi
  exact ⟨add_le_add le_rfl lo, add_le_add le_rfl hi⟩

/-- **Uniform collision bound for an adversarial schedule.** For two copies of the same
irreducible finite reversible walk, the expected number of moves until they meet is at
most twice the largest single-walk mean hitting time. The scheduler can choose ownership
of each move adaptively; simultaneous moves or advance inspection of the fresh step are
not allowed. Self-loops of the original walk still count as moves.

Source: D. Coppersmith, P. Tetali and P. Winkler, *Collisions among random walks on a
graph*, SIAM J. Discrete Math. 6 (1993), 363–374 (not read; unverified).
Deduction here from Aldous and Fill,
[§3.1.1, Proposition 3.3, pp. 60–61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=60),
for finite reversible stochastic matrices. -/
public theorem meeting_le_twice_hit (irr : P.IsIrreducible) (rev : P.IsReversible)
    (play : Scheduled P μ ℱ X) (x y : V) (init : X 0 =ᵐ[μ] fun _ ↦ (x, y)) :
    (∫⁻ w, ENat.toENNReal (meeting X w) ∂μ) ≤
      ENNReal.ofReal (2 * univ.sup' univ_nonempty (fun z : V × V ↦ hit P z.1 z.2)) := by
  obtain ⟨d, _, bal⟩ := rev
  let t := univ.sup' univ_nonempty (fun z : V × V ↦ hit P z.1 z.2)
  have maxh (u v : V) : hit P u v ≤ t := le_sup' (fun z : V × V ↦ hit P z.1 z.2) (mem_univ (u, v))
  have range z : 0 ≤ targetMean P d z ∧ targetMean P d z ≤ t := by
    refine ⟨sum_nonneg (fun i _ ↦ mul_nonneg (d.nonneg i) ENNReal.toReal_nonneg), ?_⟩
    calc
      _ ≤ ∑ i, d.val i * t := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (maxh i z) (d.nonneg i)
      _ = t := by rw [← sum_mul, d.sum_one, one_mul]
  have E := scheduler_bounds P irr d bal play x y init range
  rw [← ENNReal.ofReal_toReal E.1.ne]; apply ENNReal.ofReal_le_ofReal
  change _ ≤ 2 * t; linarith only [E.2.2, (range y).1, maxh x y]

/-- **Keeping one token fixed gives an admissible schedule.** On the canonical single-walk
path space the pair $(X_n,y)$ is a scheduled walk, as is $(y,X_n)$: take the left-choice
probability identically one or zero respectively. Starting at $x$, either schedule meets
at the ordinary first hit of the fixed token's vertex $y$.

Source: fixed-token strategies in the remarks after Aldous and Fill,
[Proposition 3.3, p. 61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=61). -/
public theorem one_token_fixed (x y : V) :
    let L n (w : ℕ → V) := (w n, y)
    let R n (w : ℕ → V) := (y, w n)
    Scheduled P law[P, x] Filtration.piLE L ∧ Scheduled P law[P, x] Filtration.piLE R ∧
    ∀ w, meeting L w = τ[y] w ∧ meeting R w = τ[y] w := by
  intro L R
  have mc := (isFiniteMarkovChain_markovChainMeasure P x).toIsMarkovChain
  have row n (g : V → ℝ) :=
    MathlibExt.Probability.MarkovChainFunctionCK.IsMarkovChain.condExp_one_step_eq_integral
      mc n (measurable_of_finite g).stronglyMeasurable
      ⟨∑ i, ‖g i‖, fun i ↦ single_le_sum (fun j _ ↦ norm_nonneg (g j)) (mem_univ i)⟩
  refine ⟨⟨(fun n ↦ (mc.adapted n).prodMk measurable_const), fun _ _ ↦ 1,
    (fun _ ↦ measurable_const), ?_⟩,
    ⟨(fun n ↦ measurable_const.prodMk (mc.adapted n)), fun _ _ ↦ 0,
      (fun _ ↦ measurable_const), ?_⟩, ?_⟩
  · intro n g; filter_upwards [row n (fun z ↦ g (z, y))] with w h; intro _
    simpa only [L, Function.comp_def, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      one_mul, sub_self, zero_mul, add_zero, integral_finiteChainKernel] using h
  · intro n g; filter_upwards [row n (fun z ↦ g (y, z))] with w h; intro _
    simpa only [R, Function.comp_def, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      zero_mul, sub_zero, one_mul, zero_add, integral_finiteChainKernel] using h
  · intro w; unfold meeting hittingAfter; constructor
    · rfl
    · have symm (j : ℕ) : (y = w j) ↔ w j = y := eq_comm
      simp [R, symm]; split_ifs <;> simp_all [Set.mem_singleton_iff] <;> rfl

/-- **Extremal starts bound the meeting mean sharply.** Suppose $x$ minimizes and $y$
maximizes the stationary-start hitting mean. From $(x,y)$ every admissible scheduler's
mean lies between $H(y,x)$ and $H(x,y)$. The fixed-token strategies give the two endpoints.

Source: Aldous and Fill,
[remarks after Proposition 3.3, p. 61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=61),
for reversible chains. -/
public theorem extremal_starts (irr : P.IsIrreducible) (d : Distribution M)
    (bal : P.DetailedBalance d)
    (play : Scheduled P μ ℱ X) (x y : V) (init : X 0 =ᵐ[μ] fun _ ↦ (x, y))
    (extreme : ∀ i, targetMean P d x ≤ targetMean P d i ∧ targetMean P d i ≤ targetMean P d y) :
    let a := (∫⁻ w, ENat.toENNReal (meeting X w) ∂μ).toReal
    hit P y x ≤ a ∧ a ≤ hit P x y := by
  intro a; have h := (scheduler_bounds P irr d bal play x y init extreme).2
  constructor <;> linarith only [h.1, h.2, hitting_symmetry P irr d bal x y]

/-- **Strategy-independent mean for symmetric hitting times.** If the one-token means
satisfy $H(i,j)=H(j,i)$, the two-token meeting time has mean exactly $H(x,y)$ for every
nonanticipating schedule from $(x,y)$. Reversibility alone does not imply this symmetry.

Source: Aldous and Fill,
[remarks after Proposition 3.3, p. 61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=61),
using constancy of $m$; symmetry of the hitting table is the equivalent condition here. -/
public theorem symmetric_mean (irr : P.IsIrreducible) (d : Distribution M)
    (bal : P.DetailedBalance d)
    (symm : ∀ a b, hit P a b = hit P b a) (play : Scheduled P μ ℱ X) (x y : V)
    (init : X 0 =ᵐ[μ] fun _ ↦ (x, y)) :
    (∫⁻ w, ENat.toENNReal (meeting X w) ∂μ).toReal = hit P x y := by
  have range (i : V) : targetMean P d y ≤ targetMean P d i ∧
      targetMean P d i ≤ targetMean P d y := by
    have h := hitting_symmetry P irr d bal i y; rw [symm i y] at h
    constructor <;> linarith only [h]
  have b := (scheduler_bounds P irr d bal play x y init range).2; linarith only [b.1, b.2]

end MathlibExt.Probability.WalkMeeting
