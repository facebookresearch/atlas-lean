/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Eigenvalues and return times of the normalized walk on a regular multigraph

For at least two vertices and positive degree, the absolute spectral expansion is the
largest absolute eigenvalue of the normalized walk on the mean-zero subspace. The proof
uses an orthonormal eigenbasis of the restriction to this subspace.

Source: S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*,
Bull. Amer. Math. Soc. 43 (2006), Section 2.

The second section drives this walk by independent uniform edge labels. In positive degree a
stationary law is constant on each component of a finite regular multigraph. The mean first
return to a vertex is its component size. See `expected_first_return` and `kac_target_set`
for the singleton and set versions, their precise sources and the finite-horizon balance.
-/

open scoped BigOperators RealInnerProductSpace

private theorem symmetric_extremal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →ₗ[ℝ] E) (hA : A.IsSymmetric) :
    ∃ (t : ℝ) (x : E), x ≠ 0 ∧ A x = t • x ∧
      ∀ y : E, ‖A y‖ ^ 2 ≤ t ^ 2 * ‖y‖ ^ 2 := by
  classical
  let n := Module.finrank ℝ E
  have hn : 0 < n := Module.finrank_pos
  let b := hA.eigenvectorBasis (n := n) rfl
  let e := hA.eigenvalues (n := n) rfl
  have hi : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => |e j|) hi
  refine ⟨e i, b i, b.toBasis.ne_zero i, hA.apply_eigenvectorBasis rfl i, ?_⟩
  intro y
  rw [← b.sum_sq_inner_left (A y), ← b.sum_sq_inner_left y, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have he : ⟪A y, b j⟫ = e j * ⟪y, b j⟫ := by
    rw [hA y (b j), hA.apply_eigenvectorBasis rfl j, real_inner_smul_right]
    rfl
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq).mpr (hmax j hj)) (sq_nonneg _)

namespace MathlibExt.Combinatorics.RotationMap

private theorem abs_eigenvalue_le_bound {V L : Type*} [Fintype V] [Fintype L]
    [Nonempty V] (G : RotationMap V L) {c t : ℝ} (hc : G.IsWalkBound c)
    (f : V → ℝ) (hf : f ≠ 0) (hm : (𝔼 v, f v) = 0)
    (he : G.normalizedWalk f = t • f) : |t| ≤ c := by
  have hne : WithLp.toLp 2 f ≠ (0 : EuclideanSpace ℝ V) := by
    intro h
    exact hf (congrArg WithLp.ofLp h)
  have hp : 0 < (𝔼 v, f v ^ 2) := by
    rw [Fintype.expect_eq_sum_div_card,
      ← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 f)]
    exact div_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hne))
      (Nat.cast_pos.mpr Fintype.card_pos)
  have hb := hc.2 f hm
  rw [he] at hb
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_expect] at hb
  have hs : t ^ 2 ≤ c ^ 2 := (mul_le_mul_iff_left₀ hp).mp hb
  simpa only [abs_of_nonneg hc.1] using (sq_le_sq).mp hs

/-- **Absolute spectral expansion as the largest eigenvalue modulus on mean-zero functions.**
For a regular multigraph on at least two vertices with positive degree, the absolute
spectral expansion is the largest modulus of an eigenvalue of the normalized walk restricted
to the functions of uniform mean zero.

Source: S. Hoory, N. Linial, A. Wigderson, *Expander Graphs and Their Applications*,
Bulletin of the American Mathematical Society 43 (2006), Section 2. -/
public theorem walkLambda_isGreatest_abs_eigenvalue {V L : Type*} [Fintype V] [Fintype L]
    [Nonempty L] (G : RotationMap V L) (hV : 1 < Fintype.card V) :
    IsGreatest {a : ℝ | ∃ (t : ℝ) (f : V → ℝ), f ≠ 0 ∧ (𝔼 v, f v) = 0 ∧
      G.normalizedWalk f = t • f ∧ a = |t|} G.walkLambda
    := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S := (EuclideanSpace.basisFun V ℝ).toBasis.sumCoords
  let M := S.ker
  have hmem (f : EuclideanSpace ℝ V) : f ∈ M ↔ (𝔼 v, f v) = 0 := by
    simp only [M, LinearMap.mem_ker]
    change S f = 0 ↔ (𝔼 v, f v) = 0
    simp only [S, Module.Basis.coe_sumCoords_of_fintype, LinearMap.sum_apply,
      Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, Fintype.expect_eq_sum_div_card,
      div_eq_zero_iff, hcard, or_false]
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let f : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single a 1 - Pi.single b 1)
  have hf : f ∈ M := by
    rw [hmem]
    simp [f, Fintype.expect_eq_sum_div_card, Finset.sum_sub_distrib]
  have hfn : (⟨f, hf⟩ : M) ≠ 0 := by
    intro h
    have ha := congrArg (fun x : M => (x : EuclideanSpace ℝ V) a) h
    simp [f, hab] at ha
  let : Nontrivial M := nontrivial_of_ne (⟨f, hf⟩ : M) 0 hfn
  let W : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
    (Fintype.card L : ℝ)⁻¹ • G.adjMatrix.toEuclideanLin
  have hW (g : EuclideanSpace ℝ V) :
      WithLp.ofLp (W g) = G.normalizedWalk (WithLp.ofLp g) := by
    funext v
    rw [G.normalizedWalk_eq_mulVec]
    rfl
  have hsym : W.IsSymmetric := by
    apply LinearMap.IsSymmetric.smul (by simp)
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      G.adjMatrix_transpose
  have hinv : ∀ g ∈ M, W g ∈ M := by
    intro g hg
    rw [hmem] at hg ⊢
    rw [hW, G.expect_normalizedWalk]
    exact hg
  let A : M →ₗ[ℝ] M := W.restrict hinv
  obtain ⟨t, x, hx, he, hb⟩ := symmetric_extremal A (hsym.restrict_invariant hinv)
  have hxn : WithLp.ofLp (x : EuclideanSpace ℝ V) ≠ 0 := by
    intro h
    apply hx
    apply Subtype.ext
    exact congrArg (WithLp.toLp 2) h
  have hxm : (𝔼 v, WithLp.ofLp (x : EuclideanSpace ℝ V) v) = 0 :=
    (hmem _).mp x.property
  have hxe : G.normalizedWalk (WithLp.ofLp (x : EuclideanSpace ℝ V)) =
      t • WithLp.ofLp (x : EuclideanSpace ℝ V) := by
    rw [← hW]
    exact congrArg (fun y : M => WithLp.ofLp (y : EuclideanSpace ℝ V)) he
  have hc : G.IsWalkBound |t| := by
    refine ⟨abs_nonneg _, ?_⟩
    intro g hg
    let y : M := ⟨WithLp.toLp 2 g, (hmem _).mpr hg⟩
    have hy := hb y
    change ‖W (WithLp.toLp 2 g)‖ ^ 2 ≤ t ^ 2 * ‖WithLp.toLp 2 g‖ ^ 2 at hy
    simp only [EuclideanSpace.real_norm_sq_eq] at hy
    change (∑ v, WithLp.ofLp (W (WithLp.toLp 2 g)) v ^ 2) ≤ t ^ 2 * ∑ v, g v ^ 2 at hy
    rw [hW] at hy
    simpa only [Fintype.expect_eq_sum_div_card, sq_abs, mul_div_assoc] using
      (div_le_div_of_nonneg_right hy (Nat.cast_nonneg (Fintype.card V)))
  have ht : G.walkLambda = |t| := le_antisymm (G.walkLambda_le_of_bound hc)
    (le_csInf ⟨|t|, hc⟩ fun _ hb => abs_eigenvalue_le_bound G hb _ hxn hxm hxe)
  refine ⟨⟨t, _, hxn, hxm, hxe, ht⟩, ?_⟩
  rintro a ⟨s, g, hgn, hgm, hge, rfl⟩
  rw [ht]
  exact abs_eigenvalue_le_bound G hc g hgn hgm hge

@[expose] public section

variable {V L : Type*}

/-! ## Uniform label trajectories and recurrence -/

open Finset Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- **Reachability by labelled edges.** A finite chain of labelled steps connects the start
and end vertices. The empty chain is allowed.

Source: D. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition,
[§1.3, p. 7](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=23), for reachability
by positive-probability steps; each label in a nonempty finite set has positive probability. -/
def LabelReaches (G : RotationMap V L) :=
  Relation.ReflTransGen (fun u v : V ↦ ∃ j : L, (G.rot (u, j)).1 = v)

variable (G : RotationMap V L)

private theorem flip_edge (x : V) (j : L) : ∃ k, (G.rot ((G.rot (x, j)).1, k)).1 = x :=
  ⟨(G.rot (x, j)).2, congrArg Prod.fst (G.rot_rot (x, j))⟩

private theorem reach_sym {x y : V} (h : G.LabelReaches x y) : G.LabelReaches y x := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => obtain ⟨j, rfl⟩ := edge; exact ih.head (G.flip_edge _ j)

variable [Fintype L] [Nonempty L]

private theorem walk_mono {f g : V → ℝ} (h : f ≤ g) : G.normalizedWalk f ≤ G.normalizedWalk g :=
  fun _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ h _) (by positivity)

omit [Nonempty L] in
private theorem walk_limit {f : ℕ → V → ℝ} {g : V → ℝ}
    (h : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (x : V) : Tendsto (fun n ↦ G.normalizedWalk (f n) x) atTop (𝓝 (G.normalizedWalk g x)) :=
  tendsto_const_nhds.mul (tendsto_finsetSum univ fun j _ ↦ h (G.rot (x, j)).1)

private theorem sum_walk [Fintype V] (f : V → ℝ) :
    ∑ x, G.normalizedWalk f x = ∑ x, f x := by
  cases isEmpty_or_nonempty V with
  | inl h => exact (Finset.sum_of_isEmpty ..).trans (Finset.sum_of_isEmpty ..).symm
  | inr h =>
    have eq := G.expect_normalizedWalk f
    simp only [Fintype.expect_eq_sum_div_card] at eq
    exact (div_left_inj₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card V : ℝ) ≠ 0)).mp eq

-- Equality in the harmonic equation forces zero squared change along every dart.
private theorem fixed_edges [Finite V] (f : V → ℝ) (fixed : G.normalizedWalk f = f)
    (x : V) (j : L) :
    f (G.rot (x, j)).1 = f x := by
  let _ := Fintype.ofFinite V
  let perm : V × L ≃ V × L := Function.Involutive.toPerm _ G.rot_rot
  have sides : (∑ p : V × L, (f (G.rot p).1) ^ 2) = ∑ p : V × L, (f p.1) ^ 2 :=
    Equiv.sum_comp perm (fun p ↦ (f p.1) ^ 2)
  have degree : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have harm (v : V) : ∑ k : L, f (G.rot (v, k)).1 = (Fintype.card L : ℝ) * f v := by
    have eq := congrFun fixed v; unfold normalizedWalk at eq; field_simp at eq; linarith
  have cross : (∑ p : V × L, f p.1 * f (G.rot p).1) = ∑ p : V × L, (f p.1) ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, harm]; simp [sq, mul_left_comm]
  have zero : ∑ p : V × L, (f (G.rot p).1 - f p.1) ^ 2 = 0 := by
    simp_rw [show ∀ a b : ℝ, (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (b * a) by intros; ring]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sides, cross]; ring
  have h := (sum_eq_zero_iff_of_nonneg (fun p _ ↦ sq_nonneg (f (G.rot p).1 - f p.1))).mp
    zero (x, j) (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

private theorem fixed_along [Finite V] {f : V → ℝ} (fixed : G.normalizedWalk f = f)
    {x y : V} (path : G.LabelReaches x y) : f x = f y := by
  induction path with
  | refl => rfl
  | tail _ edge ih =>
    obtain ⟨j, rfl⟩ := edge
    exact ih.trans (G.fixed_edges f fixed _ j).symm

/-- **Harmonic functions on a connected regular multigraph are constant.**
On a finite connected multigraph of positive degree, if a real function agrees at every vertex
with its average over incident labels, then $f(x)=f(y)$ for every two vertices $x,y$.

Source: Levin and Peres, *Markov Chains and Mixing Times*, second edition,
[Lemma 1.16, pp. 12–13](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=28),
for a finite irreducible chain. Each edge label has positive probability in this walk. -/
theorem harmonic_constant_of_connected [Finite V] (connected : ∀ x y, G.LabelReaches x y)
    (f : V → ℝ) (fixed : G.normalizedWalk f = f) (x y : V) : f x = f y :=
  G.fixed_along fixed (connected x y)

/-- **Stationarity on a possibly disconnected regular multigraph.** For a uniform choice of
edge label at every step, a probability law is stationary exactly when its masses are constant
on each connected component. On a nonempty connected graph the uniform law is therefore the
unique stationary law. This does not require aperiodicity.

Source: D. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition,
[Example 1.12 and Corollary 1.17, pp. 9–10, 13](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=29),
for stationarity by degree and irreducible uniqueness. The componentwise statement for
labelled edges and loops is proved here. -/
theorem stationary_component_iff [Fintype V] [Nonempty V] [DecidableEq V] (p : PMF V) :
    let station := ∀ y, ∑ x, (p x).toReal * (G.adjMatrix x y / Fintype.card L) = (p y).toReal
    (station ↔ ∀ x y, G.LabelReaches x y → p x = p y) ∧
      ((∀ x y, G.LabelReaches x y) → (station ↔ p = PMF.uniformFintype V)) := by
  intro station
  let f := fun x ↦ (p x).toReal
  have step (v : V) : ∑ x, f x * (G.adjMatrix x v / Fintype.card L) = G.normalizedWalk f v := by
    rw [G.normalizedWalk_eq_mulVec]; change _ = _ * ∑ x, G.adjMatrix v x * f x
    rw [mul_sum]; apply sum_congr rfl; intro x _
    have sym := congrArg (fun A : Matrix V V ℝ ↦ A v x) G.adjMatrix_transpose
    change G.adjMatrix x v = G.adjMatrix v x at sym; rw [sym]; ring
  have harmonic (h : station) : G.normalizedWalk f = f :=
    funext fun v ↦ (step v).symm.trans (h v)
  have prob_eq {x y : V} (he : f x = f y) : p x = p y :=
    (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _) (p.apply_ne_top _)).mp he
  have iff : station ↔ ∀ x y, G.LabelReaches x y → p x = p y := by
    constructor
    · exact fun h _ _ path ↦ prob_eq (G.fixed_along (harmonic h) path)
    · intro h v; rw [step]; change G.normalizedWalk f v = f v
      have each (j : L) : f (G.rot (v, j)).1 = f v :=
        congrArg ENNReal.toReal (h v _ (.single ⟨j, rfl⟩)).symm
      simpa only [normalizedWalk, each] using congrFun (G.normalizedWalk_const (f v)) v
  refine ⟨iff, fun connected ↦ ?_⟩; constructor
  · intro h; apply PMF.ext; intro v
    have total := p.tsum_coe; rw [tsum_fintype] at total
    have same (x : V) : p x = p v :=
      prob_eq (G.harmonic_constant_of_connected connected f (harmonic h) x v)
    simp_rw [same] at total; rw [sum_const, card_univ, nsmul_eq_mul] at total
    rw [PMF.uniformFintype_apply]
    have nz : (Fintype.card V : ENNReal) ≠ 0 := by simp [Fintype.card_ne_zero]
    calc
      p v = (Fintype.card V : ENNReal)⁻¹ * ((Fintype.card V : ENNReal) * p v) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel nz (ENNReal.natCast_ne_top _), one_mul]
      _ = _ := by rw [total, mul_one]
  · rintro rfl; apply iff.mpr; intro x y _; simp [PMF.uniformFintype_apply]

variable [DecidableEq V]

/-- **Hitting probability by a finite horizon.** The finite-horizon hitting recursion for a
target set $B$: `hitBy B n x` is $1$ when $x\in B$; otherwise it is $0$ for $n=0$ and, for
$n+1$, the average over edge labels of `hitBy B n` at the neighbour along that label.
`target_visit_probability` identifies it with the probability, starting at $x$, of a visit to
$B$ by time $n$, counting time zero.

Source: Levin and Peres, *Markov Chains and Mixing Times*, second edition,
[§1.5.2, p. 10](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=26), for hitting
times including time zero. The finite-horizon recursion for a target set is used here. -/
noncomputable def hitBy (B : Finset V) : ℕ → V → ℝ
  | 0, x => if x ∈ B then 1 else 0
  | n + 1, x => if x ∈ B then 1 else G.normalizedWalk (hitBy B n) x

private theorem hit_bounds (B : Finset V) (n : ℕ) (x : V) :
    0 ≤ G.hitBy B n x ∧ G.hitBy B n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp only [hitBy]; split <;> norm_num
  | succ n ih =>
    by_cases here : x ∈ B
    · simp [hitBy, here]
    · rw [hitBy, ite_eq_right here]; exact ⟨(congrFun (G.normalizedWalk_const 0) x) ▸
        G.walk_mono (f := fun _ ↦ 0) (fun v ↦ (ih v).1) x,
        (congrFun (G.normalizedWalk_const 1) x) ▸ G.walk_mono (g := fun _ ↦ 1) (fun v ↦ (ih v).2) x⟩

private theorem hit_mono (B : Finset V) (x : V) : Monotone (fun n ↦ G.hitBy B n x) := by
  apply monotone_nat_of_le_succ; intro n; induction n generalizing x with
  | zero =>
    by_cases h : x ∈ B <;> simp [hitBy, h]
    simpa only [hitBy, ite_eq_right h] using (G.hit_bounds B 1 x).1
  | succ n ih =>
    by_cases h : x ∈ B
    · simp only [hitBy, ite_eq_left h, le_refl]
    · simp only [hitBy, ite_eq_right h]; exact G.walk_mono (fun v ↦ ih v) x

omit [Nonempty L] in
private theorem hit_target {B : Finset V} {x : V} (h : x ∈ B) (n : ℕ) : G.hitBy B n x = 1 := by
  cases n <;> simp [hitBy, h]

open scoped Classical in
private theorem hit_limit [Finite V] (B : Finset V) (x : V) :
    Tendsto (fun n ↦ G.hitBy B n x) atTop (𝓝 (if ∃ v ∈ B, G.LabelReaches x v then 1 else 0)) := by
  classical
  let _ : Nonempty V := ⟨x⟩
  let _ := Fintype.ofFinite V
  let h := fun x ↦ ⨆ n, G.hitBy B n x
  have converges (v : V) : Tendsto (fun n ↦ G.hitBy B n v) atTop (𝓝 (h v)) :=
    tendsto_atTop_ciSup (G.hit_mono B v) ⟨1, fun _ ⟨n, eq⟩ ↦ eq ▸ (G.hit_bounds B n v).2⟩
  have bounded (v : V) : h v ≤ 1 := le_of_tendsto' (converges v) fun n ↦ (G.hit_bounds B n v).2
  have one {v : V} (mem : v ∈ B) : h v = 1 := tendsto_nhds_unique (converges v)
    (by simpa only [fun n ↦ G.hit_target mem n] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)))
  have above (v : V) : G.normalizedWalk h v ≤ h v := by
    by_cases mem : v ∈ B
    · rw [one mem]; exact (congrFun (G.normalizedWalk_const 1) v) ▸ G.walk_mono bounded v
    · have succ := (converges v).comp (tendsto_add_atTop_nat 1)
      change Tendsto (fun n ↦ G.hitBy B (n + 1) v) atTop (𝓝 (h v)) at succ
      simp only [hitBy, ite_eq_right mem] at succ
      exact (tendsto_nhds_unique (G.walk_limit converges v) succ).le
  have fixed : G.normalizedWalk h = h := by
    funext v; have zero : ∑ w, (h w - G.normalizedWalk h w) = 0 := by
      rw [sum_sub_distrib, G.sum_walk, sub_self]
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun w _ ↦ sub_nonneg.mpr (above w))).mp
      zero v (Finset.mem_univ _))).symm
  by_cases reaches : ∃ v ∈ B, G.LabelReaches x v
  · rw [ite_eq_left reaches]; obtain ⟨v, mem, path⟩ := reaches
    have along : h x = h v := G.fixed_along fixed path
    simpa only [← one mem, ← along] using converges x
  · rw [ite_eq_right reaches]
    have none (n : ℕ) (y : V) (out : ¬∃ v ∈ B, G.LabelReaches y v) : G.hitBy B n y = 0 := by
      have absent : y ∉ B := fun mem ↦ out ⟨y, mem, .refl⟩
      induction n generalizing y with
      | zero => simp [hitBy, absent]
      | succ n ih =>
        rw [hitBy, ite_eq_right absent]; unfold normalizedWalk
        have step (j : L) : G.hitBy B n (G.rot (y, j)).1 = 0 := by
          apply ih <;> intro bad
          · obtain ⟨v, m, p⟩ := bad; exact out ⟨v, m, p.head ⟨j, rfl⟩⟩
          · exact out ⟨_, bad, .single ⟨j, rfl⟩⟩
        simp [step]
    simpa only [fun n ↦ none n x reaches] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))

/-- **Position after following a stream of edge labels.** Time zero is the given start;
at each positive step the next label specifies the dart to follow, also at loops.

Source: Levin and Peres, *Markov Chains and Mixing Times*, second edition,
[§1.2 and Example 1.12](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=25),
for random mappings and simple random walk. Here a fixed label stream specifies a trajectory. -/
def labelPosition (x : V) (ω : ℕ → L) : ℕ → V
  | 0 => x
  | n + 1 => (G.rot (labelPosition x ω n, ω n)).1

omit [Fintype L] [Nonempty L] [DecidableEq V] in
private theorem position_shift (x : V) (ω : ℕ → L) (n : ℕ) :
    G.labelPosition x ω (n + 1) = G.labelPosition (G.rot (x, ω 0)).1 (fun k ↦ ω (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [labelPosition, ih]; rfl

private def visits (B : Finset V) : (n : ℕ) → V → (Fin n → L) → Bool
  | 0, x, _ => decide (x ∈ B)
  | n + 1, x, a => decide (x ∈ B) || visits B n (G.rot (x, a 0)).1 (Fin.tail a)

private def prefixWord (n : ℕ) (ω : ℕ → L) (i : Fin n) := ω i.val

omit [Fintype L] [Nonempty L] in
private theorem visits_iff (B : Finset V) (n : ℕ) (x : V) (ω : ℕ → L) :
    G.visits B n x (prefixWord n ω) = true ↔ ∃ j ≤ n, G.labelPosition x ω j ∈ B := by
  induction n generalizing x ω with
  | zero => simp [visits, labelPosition]
  | succ n ih =>
    simp only [visits, Bool.or_eq_true, decide_eq_true_eq]
    change (x ∈ B ∨ G.visits B n (G.rot (x, ω 0)).1 (prefixWord n (fun k ↦ ω (k + 1))) = true) ↔ _
    rw [ih]; constructor
    · rintro (h|⟨j, le, h⟩)
      · exact ⟨0, Nat.zero_le _, h⟩
      · exact ⟨j + 1, by omega, (G.position_shift x ω j) ▸ h⟩
    · rintro ⟨j, le, h⟩; cases j with
      | zero => exact Or.inl h
      | succ j => exact Or.inr ⟨j, by omega, (G.position_shift x ω j) ▸ h⟩

private def survivesWord (B : Finset V) : (n : ℕ) → V → (Fin n → L) → Bool
  | 0, _, _ => true
  | n + 1, x, a => !(G.visits B n (G.rot (x, a 0)).1 (Fin.tail a))

omit [Fintype L] [Nonempty L] in
private theorem survives_iff (B : Finset V) (n : ℕ) (x : V) (ω : ℕ → L) :
    G.survivesWord B n x (prefixWord n ω) = true ↔
      (n : WithTop ℕ) < hittingAfter (fun j w ↦ G.labelPosition x w j) (↑B : Set V) 1 ω := by
  have hits : hittingAfter (fun j w ↦ G.labelPosition x w j) (↑B : Set V) 1 ω ≤ (n : WithTop ℕ) ↔
      ∃ j ∈ Set.Icc 1 n, G.labelPosition x ω j ∈ B := hittingAfter_le_iff
  rw [← not_le, hits]; cases n with
  | zero => simp [survivesWord]
  | succ n =>
    change (!G.visits B n (G.rot (x, ω 0)).1 (prefixWord n (fun k ↦ ω (k + 1)))) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, G.visits_iff]; apply not_congr; constructor
    · rintro ⟨j, le, h⟩; exact ⟨j + 1, ⟨by omega, by omega⟩, (G.position_shift x ω j) ▸ h⟩
    · rintro ⟨j, ⟨pos, le⟩, h⟩; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact ⟨j, by omega, (G.position_shift x ω j) ▸ h⟩

omit [Nonempty L] in
private theorem split_mean (n : ℕ) (f : (Fin (n + 1) → L) → ℝ) :
    (𝔼 a, f a) = 𝔼 j : L, 𝔼 a : Fin n → L, f (Fin.cons j a) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ L)
  calc
    _ = 𝔼 p : L × (Fin n → L), f (e p) := (Fintype.expect_equiv e _ _ (fun p ↦ rfl)).symm
    _ = _ := by
      have h := Finset.expect_product (univ : Finset L) (univ : Finset (Fin n → L))
        (fun p ↦ f (e p))
      rw [Finset.univ_product_univ] at h; exact h

private theorem hit_mean (B : Finset V) (n : ℕ) (x : V) :
    (𝔼 a : Fin n → L, (if G.visits B n x a then (1 : ℝ) else 0)) = G.hitBy B n x := by
  induction n generalizing x with
  | zero => by_cases here : x ∈ B <;> simp [visits, hitBy, here]
  | succ n ih =>
    rw [split_mean]; by_cases here : x ∈ B
    · simp [visits, hitBy, here]
    · simp only [visits, decide_eq_false here, Bool.false_or, Fin.cons_zero, Fin.tail_cons, ih,
        hitBy, ite_eq_right here]
      rw [Fintype.expect_eq_sum_div_card]; exact div_eq_inv_mul ..

private noncomputable def survival (B : Finset V) : ℕ → V → ℝ
  | 0, _ => 1
  | n + 1, x => 1 - G.normalizedWalk (G.hitBy B n) x

private theorem survival_mean (B : Finset V) (n : ℕ) (x : V) :
    (𝔼 a : Fin n → L, (if G.survivesWord B n x a then (1 : ℝ) else 0)) = G.survival B n x := by
  cases n with
  | zero => simp [survivesWord, survival]
  | succ n =>
    rw [split_mean]; simp only [survivesWord, Fin.cons_zero, Fin.tail_cons]
    have flip (b : Bool) : (if !b then (1 : ℝ) else 0) = 1 - (if b then 1 else 0) := by
      cases b <;> norm_num
    simp_rw [flip, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, G.hit_mean]
    rw [Fintype.expect_eq_sum_div_card]; simp [survival, normalizedWalk, div_eq_inv_mul]

section PathLaw
variable [MeasurableSpace L] [MeasurableSingletonClass L]

/-- **Independent uniform edge labels.** The infinite label stream has the countable product
of uniform label laws. Parallel edges leading to the same vertex still use distinct labels.

Source: Levin and Peres, *Markov Chains and Mixing Times*, second edition,
[§1.2, pp. 5–6](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=21),
for driving a finite chain by independent random choices. -/
noncomputable def labelStreamLaw (L : Type*) [Fintype L] [Nonempty L] [MeasurableSpace L] :
    Measure (ℕ → L) :=
  Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformFintype L).toMeasure)

private theorem wordLaw (n : ℕ) : (labelStreamLaw L).map (prefixWord n) =
    (PMF.uniformFintype (Fin n → L)).toMeasure := by
  classical
  let μ := (PMF.uniformFintype L).toMeasure
  have proj : Measurable (prefixWord n : (ℕ → L) → Fin n → L) :=
    Measurable.of_eval (fun j ↦ measurable_pi_apply j.val)
  apply Measure.ext_of_singleton; intro a
  let cell (j : ℕ) : Set L := if h : j < n then {a ⟨j, h⟩} else Set.univ
  have ev : (prefixWord n) ⁻¹' {a} = (↑(range n) : Set ℕ).pi cell := by
    ext w; change (prefixWord n w = a) ↔ ∀ j ∈ range n, w j ∈ cell j
    constructor
    · intro eq j hj; have lt := mem_range.mp hj
      simpa [cell, lt, prefixWord] using congrFun eq ⟨j, lt⟩
    · intro eq; funext j; simpa [cell, j.isLt, prefixWord] using eq j.val (mem_range.mpr j.isLt)
  rw [Measure.map_apply proj (measurableSet_singleton _), ev, labelStreamLaw, Measure.infinitePi_pi]
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
    have factor (j) (hj : j ∈ range n) : μ (cell j) = (Fintype.card L : ENNReal)⁻¹ := by
      simp [μ, cell, mem_range.mp hj, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply]
    change (∏ j ∈ range n, μ (cell j)) = _
    rw [prod_congr rfl factor]; simp [ENNReal.inv_pow]
  · exact fun j _ ↦ (Set.toFinite _).measurableSet

private theorem cylinder_bool (n : ℕ) (f : (Fin n → L) → Bool) :
    labelStreamLaw L {w | f (prefixWord n w)} =
      ENNReal.ofReal (𝔼 a, if f a then (1 : ℝ) else 0) := by
  classical
  let S := {a | f a = true}; have meas := (Set.toFinite S).measurableSet
  have proj : Measurable (prefixWord n : (ℕ → L) → Fin n → L) :=
    Measurable.of_eval (fun j ↦ measurable_pi_apply j.val)
  change labelStreamLaw L ((prefixWord n) ⁻¹' S) = _
  rw [← Measure.map_apply proj meas, wordLaw, PMF.toMeasure_apply_fintype,
    Fintype.expect_eq_sum_div_card,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos : (0 : ℝ) <
      Fintype.card (Fin n → L)),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by split <;> norm_num),
    div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl; intro a _; by_cases b : f a = true <;> simp [S, b, PMF.uniformFintype_apply]

omit [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L] in
private theorem tail_event (B : Finset V) (n : ℕ) (x : V) :
    {w | (n : WithTop ℕ) < hittingAfter (fun j ω ↦ G.labelPosition x ω j) (↑B : Set V) 1 w} =
      {w | G.survivesWord B n x (prefixWord n w) = true} :=
    Set.ext (fun w ↦ (G.survives_iff B n x w).symm)

private theorem measure_tail (B : Finset V) (n : ℕ) (x : V) :
    labelStreamLaw L {w | (n : WithTop ℕ) <
      hittingAfter (fun j ω ↦ G.labelPosition x ω j) (↑B : Set V) 1 w} =
      ENNReal.ofReal (G.survival B n x) := by
  rw [G.tail_event, ← G.survival_mean]; exact cylinder_bool _ _

end PathLaw

section MeanReturn
variable [Fintype V]

private theorem mass_balance (B : Finset V) (n : ℕ) :
    ∑ x ∈ B, ∑ j ∈ range (n + 1), G.survival B j x = ∑ v, G.hitBy B n v := by
  induction n with
  | zero => simp [survival, hitBy]
  | succ n ih =>
    have step (v : V) : G.hitBy B (n + 1) v = G.normalizedWalk (G.hitBy B n) v +
        if v ∈ B then G.survival B (n + 1) v else 0 := by
      by_cases here : v ∈ B <;> simp [hitBy, survival, here]
    simp_rw [sum_range_succ (n := n + 1)]; rw [sum_add_distrib, ih]
    simp_rw [step]; rw [sum_add_distrib, G.sum_walk]; simp

omit [Fintype V] in
private theorem tail_nonneg (B : Finset V) (n : ℕ) (x : V) : 0 ≤ G.survival B n x := by
  rw [← G.survival_mean]; exact Finset.expect_nonneg (fun a _ ↦ by split <;> norm_num)

open scoped Classical in
private theorem total_tail (B : Finset V) :
    HasSum (fun n ↦ ∑ x ∈ B, G.survival B n x)
      ((univ.filter (fun x ↦ ∃ v ∈ B, G.LabelReaches x v)).card : ℝ) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun n ↦ sum_nonneg (fun x _ ↦ G.tail_nonneg B n x)) _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  have seq (n : ℕ) : ∑ j ∈ range (n + 1), ∑ x ∈ B, G.survival B j x = ∑ v, G.hitBy B n v := by
    rw [sum_comm, G.mass_balance]
  simp only [seq]
  have lim := tendsto_finsetSum (s := (univ : Finset V)) (fun v _ ↦ G.hit_limit B v)
  simpa using lim

variable [MeasurableSpace L] [MeasurableSingletonClass L]

/-- **Positive hitting time of a set of vertices.** On a label trajectory from $x$, take the
first time $j\ge1$ at which the walk visits $B$, with value $+\infty$ if it never does. When
$x$ belongs to $B$ this is the first return, not a time-zero visit.

Source: Levin and Peres, *Markov Chains and Mixing Times*, second edition,
[§1.5.2, p. 10](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=26), for the
positive hitting-time convention. -/
noncomputable def positiveHit (B : Finset V) (x : V) (ω : ℕ → L) : ℝ≥0∞ :=
  ENat.toENNReal (hittingAfter (fun j w ↦ G.labelPosition x w j) (↑B : Set V) 1 ω)

private theorem tail_series (z : WithTop ℕ) : ENat.toENNReal z =
    ∑' n : ℕ, if (n : WithTop ℕ) < z then (1 : ℝ≥0∞) else 0 := by
  induction z using WithTop.recTopCoe with
  | top =>
    simp only [WithTop.natCast_lt_top, ite_true, ENNReal.tsum_one, ENat.card_eq_top_of_infinite]
    exact ENat.toENNReal_top
  | coe m =>
    change (m : ℝ≥0∞) = ∑' n : ℕ, if (n : WithTop ℕ) < WithTop.some m then (1 : ℝ≥0∞) else 0
    have cv (n : ℕ) : ((n : WithTop ℕ) < WithTop.some m) ↔ n < m := WithTop.coe_lt_coe
    simp_rw [cv]
    rw [tsum_eq_sum (s := range m)
      (fun j out ↦ ite_eq_right (fun h ↦ out (Finset.mem_range.mpr h)))]
    rw [sum_congr rfl (fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj))]; simp

omit [Fintype V] in
private theorem expected_tail (B : Finset V) (x : V) :
    ∫⁻ ω, G.positiveHit B x ω ∂labelStreamLaw L = ∑' n, ENNReal.ofReal (G.survival B n x) := by
  let H := fun n : ℕ ↦ {w | (n : WithTop ℕ) <
    hittingAfter (fun j ω ↦ G.labelPosition x ω j) (↑B : Set V) 1 w}
  have measurable (n) : MeasurableSet (H n) := by
    rw [show H n = _ from G.tail_event B n x]
    exact ((Set.toFinite {a | G.survivesWord B n x a = true}).measurableSet).preimage
      (show Measurable (prefixWord n : (ℕ → L) → Fin n → L) from
        Measurable.of_eval (fun j ↦ measurable_pi_apply j.val))
  have series (ω) : G.positiveHit B x ω = ∑' n, (H n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    rw [positiveHit, tail_series]; apply tsum_congr; intro n
    classical
    simp [H, Set.indicator_apply]
  simp_rw [series]
  rw [lintegral_tsum (fun n ↦ (measurable_const.indicator (measurable n)).aemeasurable)]
  apply tsum_congr; intro n
  exact (lintegral_indicator_one (measurable n)).trans (G.measure_tail B n x)

open scoped Classical in
/-- **Return-time identity for several targets, component by component.** The sum of the
expected positive return times over starting vertices in $B$ equals the number of vertices
in components meeting $B$. At finite horizon $n$, the sum over $x\in B$ and $j\le n$ of the
probability that the first return from $x$ to $B$ comes after step $j$ equals
$\sum_v$ `hitBy B n v`; by `target_visit_probability` this is the summed probability, from
every vertex, of visiting $B$ by time $n$. Non-hits have infinite time; no conditioning on
return is imposed.

Source: Levin and Peres, *Markov Chains and Mixing Times*, second edition,
[Lemma 21.12, Eq. (21.6), p. 296](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=312), for the stationary
return identity in an irreducible chain. The disconnected identity and exact finite-horizon
balance for labelled walks are proved here. -/
theorem kac_target_set (B : Finset V) :
    (∑ x ∈ B, ∫⁻ ω, G.positiveHit B x ω ∂labelStreamLaw L) =
      ((univ.filter (fun x ↦ ∃ v ∈ B, G.LabelReaches x v)).card : ℝ≥0∞) ∧
    ∀ n, (∑ x ∈ B, ∑ j ∈ range (n + 1), labelStreamLaw L
      {ω | (j : WithTop ℕ) < hittingAfter (fun t w ↦ G.labelPosition x w t) (↑B : Set V) 1 ω}) =
        ENNReal.ofReal (∑ v, G.hitBy B n v) := by
  constructor
  · simp_rw [G.expected_tail]
    rw [← Summable.tsum_finsetSum (f := fun x n ↦ ENNReal.ofReal (G.survival B n x))
      (fun _ _ ↦ CompleteLattice.summable)]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ G.tail_nonneg B _ x)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ sum_nonneg fun x _ ↦ G.tail_nonneg B n x)
      (G.total_tail B).summable, (G.total_tail B).tsum_eq, ENNReal.ofReal_natCast]
  · intro n; simp_rw [G.measure_tail]; rw [← G.mass_balance]
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ sum_nonneg (fun j _ ↦ G.tail_nonneg B j x))]
    apply sum_congr rfl; intro x _
    exact (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ G.tail_nonneg B j x)).symm

open scoped Classical in
/-- **Stationarity and mean first return on a regular multigraph.** A uniform-label walk
returns to its start in mean time equal to its component size. In a connected graph this is
$n$, the number of vertices, and the uniform law is the unique stationary distribution.
Without connectedness the mean is still at most $n\le10n^2$.
The equality holds for periodic chains and for components consisting only of loops.

Source: Levin and Peres, *Markov Chains and Mixing Times*, second edition,
[Example 1.12, Corollary 1.17 and Proposition 1.19, pp. 9–10, 13](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=29),
for the regular stationary law and reciprocal return-time formula in an irreducible chain.
The component form is obtained here for the labelled model. -/
theorem expected_first_return (u : V) :
    let E := ∫⁻ ω, G.positiveHit {u} u ω ∂labelStreamLaw L
    E = ((univ.filter (fun x ↦ G.LabelReaches u x)).card : ℝ≥0∞) ∧
    ((∀ x y, G.LabelReaches x y) → E = Fintype.card V ∧ ∀ p : PMF V,
      (∀ y, ∑ x, (p x).toReal * (G.adjMatrix x y / Fintype.card L) = (p y).toReal) ↔
        p = @PMF.uniformFintype V _ ⟨u⟩) ∧
    E ≤ Fintype.card V ∧ Fintype.card V ≤ 10 * (Fintype.card V) ^ 2 := by
  intro E
  let _ : Nonempty V := ⟨u⟩
  have raw := (G.kac_target_set {u}).1
  have same (x : V) : G.LabelReaches x u ↔ G.LabelReaches u x := ⟨G.reach_sym, G.reach_sym⟩
  have eq : E = ((univ.filter (fun x ↦ G.LabelReaches u x)).card : ℝ≥0∞) := by
    simpa [E, same] using raw
  refine ⟨eq, fun connected ↦ ?_, ?_, ?_⟩
  · exact ⟨by simpa [connected] using eq, fun p ↦ (G.stationary_component_iff p).2 connected⟩
  · rw [eq]; exact_mod_cast Finset.card_le_univ _
  · nlinarith [Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := V))]

omit [Fintype V] in
open scoped Classical in
/-- **Hitting a target set with probability zero or one.** The probability of a visit to $B$
by time $n$ is its finite-horizon hitting probability. The probability of ever visiting $B$
is one if some target is in the starting component and zero otherwise, even for a periodic
walk. The first observation here is at time zero.

Source: Levin and Peres, *Markov Chains and Mixing Times*, second edition,
[§1.5.2, Lemma 1.13, p. 10](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=26),
for finite mean hitting times in an irreducible finite chain. The set-valued, disconnected
version and the label-cylinder identity are proved here. -/
theorem target_visit_probability [Finite V] (B : Finset V) (x : V) :
    (∀ n, labelStreamLaw L {ω | ∃ j ≤ n, G.labelPosition x ω j ∈ B} =
      ENNReal.ofReal (G.hitBy B n x)) ∧
    labelStreamLaw L {ω | ∃ j, G.labelPosition x ω j ∈ B} =
      if ∃ v ∈ B, G.LabelReaches x v then 1 else 0 := by
  let C := fun n : ℕ ↦ {ω | ∃ j ≤ n, G.labelPosition x ω j ∈ B}
  have finite (n : ℕ) : labelStreamLaw L (C n) = ENNReal.ofReal (G.hitBy B n x) := by
    have ev : C n = {ω | G.visits B n x (prefixWord n ω) = true} :=
      Set.ext fun w ↦ (G.visits_iff B n x w).symm
    rw [ev, ← G.hit_mean]; exact cylinder_bool _ _
  refine ⟨finite, ?_⟩
  have all : {ω | ∃ j, G.labelPosition x ω j ∈ B} = ⋃ n, C n := by
    ext w; constructor
    · rintro ⟨j, h⟩; exact mem_iUnion.mpr ⟨j, j, le_rfl, h⟩
    · intro h; obtain ⟨n, j, _, hj⟩ := mem_iUnion.mp h; exact ⟨j, hj⟩
  rw [all]
  have mono : Monotone C := fun _ _ le _ ⟨j, hj, yes⟩ ↦ ⟨j, hj.trans le, yes⟩
  apply tendsto_nhds_unique (tendsto_measure_iUnion_atTop mono)
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (G.hit_limit B x)
  simpa only [Function.comp_def, finite, apply_ite ENNReal.ofReal, ENNReal.ofReal_one,
    ENNReal.ofReal_zero] using lim

end MeanReturn

end

end MathlibExt.Combinatorics.RotationMap
