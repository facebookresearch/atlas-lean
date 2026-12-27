/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import MathlibExt.Probability.LegendreTransform
public import Domains.Biology.Biophysics.CurrentFluctuationTheorem
import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed

/-!
# Fluctuation symmetry of chord currents

The spanning tree determines a vertex potential. After rescaling by its exponential, the tilted
matrix for the reflected parameter is the transpose of the original one. A positive Perron vector
therefore yields the same growth rate for the two tilts.

## References

* [D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg network theory*
  (arXiv v3, eq. (39))][andrieux2006currentsv3].
* [D. Andrieux and P. Gaspard, *Fluctuation theorem for currents and Schnakenberg network theory*
  (journal version, §III, eq. (39))][andrieux2007currents].
* [J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems* (p. 571)][schnakenberg1976network].
-/

namespace WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted

open Filter Topology MathlibExt.Probability.LegendreTransform
open scoped InnerProductSpace

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι]

@[expose] public section

/-- Given `hT : M.T.IsTree`, the unique simple path (walk) in the spanning tree `M.T` from `v` to
`w`. -/
noncomputable def SchnakenbergNetwork.treePath (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree)
    (v w : Ω) : M.T.Walk v w :=
  (hT.existsUnique_path v w).choose

/-- The **affinity** of the fundamental cycle of chord `l = (a, b)`:
`ln (W(a → b) / W(b → a)) + ∑ ln (W(u → v) / W(v → u))` over the steps `u → v` of the tree path
from `b` back to `a`. -/
noncomputable def SchnakenbergNetwork.affinity (M : SchnakenbergNetwork Ω ι) (hT : M.T.IsTree)
    (l : ι) : ℝ :=
  Real.log (M.W (M.chord l).1 (M.chord l).2 / M.W (M.chord l).2 (M.chord l).1) +
    ((M.treePath hT (M.chord l).2 (M.chord l).1).darts.map fun d =>
      Real.log (M.W d.fst d.snd / M.W d.snd d.fst)).sum

/-- The **current generating function** `E_{ω₀}[exp(-∑_l λ_l G_l(t))] = ∑_{ω'} (exp(t L_λ))(ω', ω₀)`
from the initial state `ω₀`. -/
noncomputable def SchnakenbergNetwork.genFun (M : SchnakenbergNetwork Ω ι) (lam : ι → ℝ)
    (t : ℝ) (ω₀ : Ω) : ℝ :=
  ∑ ω', NormedSpace.exp (t • M.tilted lam) ω' ω₀

/-- `Q(λ) = lim_{t → ∞} -(1/t) ln E_{ω₀}[exp(-∑_l λ_l G_l(t))]` (from any fixed initial state; its
existence and independence of the state are part of `Q_symm`). -/
noncomputable def SchnakenbergNetwork.Q (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (lam : ι → ℝ) :
    ℝ :=
  limUnder atTop fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t ω₀)

/-- **Legendre transform of `Q`.** `H(α) = Λ^*(-α)` for `Λ = -Q`, where
`Λ^*(x) = sup_y (⟨y, x⟩ - Λ(y))` is the extended-real Legendre transform on `ℝ^d`, `d = |ι|`, with
the chords numbered `0, …, d - 1`; equivalently `H(α) = sup_λ [Q(λ) - λ·α]`, in `[-∞, ∞]`. -/
noncomputable def SchnakenbergNetwork.H (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (α : ι → ℝ) :
    EReal :=
  legendreTransform
    (fun y : EuclideanSpace ℝ (Fin (Fintype.card ι)) =>
      -((M.Q ω₀ fun l => y (Fintype.equivFin ι l) : ℝ) : EReal))
    (WithLp.toLp 2 fun i => -α ((Fintype.equivFin ι).symm i))

/-- **`H` as a supremum.** For every initial state `ω₀` and every `α`,
`H(α) = sup_λ [Q(λ) - λ·α]` in `[-∞, ∞]`, the supremum taken over all real `λ`. -/
theorem SchnakenbergNetwork.H_eq_iSup (M : SchnakenbergNetwork Ω ι) (ω₀ : Ω) (α : ι → ℝ) :
    M.H ω₀ α = ⨆ lam : ι → ℝ, ((M.Q ω₀ lam - ∑ l, lam l * α l : ℝ) : EReal) := by
  rw [SchnakenbergNetwork.H, legendreTransform_eq_iSup]
  set e := Fintype.equivFin ι
  let φ : (ι → ℝ) ≃ EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    { toFun := fun lam => WithLp.toLp 2 fun i => lam (e.symm i)
      invFun := fun y l => y (e l)
      left_inv := fun lam => by funext l; simp only [Equiv.symm_apply_apply]
      right_inv := fun y => by ext i; simp only [Equiv.apply_symm_apply] }
  rw [← φ.iSup_comp]
  congr 1
  funext lam
  have hQ : (fun l => (φ lam) (e l)) = lam := by
    funext l
    simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply, φ]
  have hinner : ⟪φ lam, WithLp.toLp 2 fun i => -α (e.symm i)⟫_ℝ = -∑ l, lam l * α l := by
    rw [PiLp.inner_apply]
    simp only [Equiv.coe_fn_mk, RCLike.inner_apply, conj_trivial, neg_mul,
      Finset.sum_neg_distrib, neg_inj, φ]
    exact (Equiv.sum_comp e.symm (fun l => α l * lam l)).trans
      (Finset.sum_congr rfl fun l _ => mul_comm _ _)
  rw [hQ, hinner, ← EReal.coe_neg, ← EReal.coe_sub]
  congr 1
  ring

end

open scoped Matrix
open MetaMathlibExt.Matrix

private lemma tilted_nonneg (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ)
    (i j : Ω) (hij : i ≠ j) : 0 ≤ M.tilted lam i j := by
  simpa only [SchnakenbergNetwork.tilted, ite_eq_right hij] using
    mul_nonneg (hM.nonneg j i) (Real.exp_pos _).le

private lemma tilted_irreducible (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ) :
    IsSupportIrreducible (M.tilted lam) := by
  apply IsSupportIrreducible.of_reachable (r := M.T.Adj)
  · intro i j
    exact (M.T.reachable_iff_reflTransGen i j).mp (hM.isTree.connected i j)
  · intro i j h
    refine ⟨h.ne, ?_⟩
    simp only [SchnakenbergNetwork.tilted, ite_eq_right h.ne]
    exact (mul_pos (hM.tree_pos j i h.symm) (Real.exp_pos _)).ne'

-- A column of the matrix exponential solves the tilted evolution, with a unit mass initially.
private lemma current_limit [Nonempty Ω] (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (lam : ι → ℝ) {r : ℝ} {v : Ω → ℝ} (hv : ∀ i, 0 < v i)
    (hLv : M.tilted lam *ᵥ v = r • v) (j : Ω) :
    Tendsto (fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t j)) atTop (𝓝 (-r)) := by
  let L := M.tilted lam
  let x (t : ℝ) (i : Ω) := NormedSpace.exp (t • L) i j
  have hx (t : ℝ) : HasDerivAt x (L *ᵥ x t) t := by
    open scoped Matrix.Norms.Operator in
      have hd := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  have hx0 (i : Ω) : x 0 i = if i = j then 1 else 0 := by
    simp [x, Matrix.one_apply]
  have hn : x 0 ≠ 0 := fun h => by simpa [hx0] using congrFun h j
  have ht := (tilted_irreducible M hM lam).tendsto_log_sum_div (tilted_nonneg M hM lam)
    hv hLv (fun t _ => hx t) (fun i => by rw [hx0]; split <;> positivity) hn
  simpa only [SchnakenbergNetwork.genFun, x, L, neg_mul, div_eq_inv_mul, mul_one] using ht.neg

-- Every antisymmetric edge weight on a tree is a difference of vertex potentials.
omit [Fintype Ω] [DecidableEq Ω] in
private lemma tree_potential {G : SimpleGraph Ω} (hT : G.IsTree) (root : Ω)
    (f : Ω → Ω → ℝ) (hf : ∀ x y, f y x = -f x y) :
    ∃ p : Ω → ℝ, ∀ ⦃x y⦄, G.Adj x y → f x y = p y - p x := by
  let path (x : Ω) := (hT.existsUnique_path root x).choose
  have hp (x : Ω) : (path x).IsPath := (hT.existsUnique_path root x).choose_spec.1
  let weight (d : G.Dart) := f d.fst d.snd
  let p (x : Ω) := ((path x).darts.map weight).sum
  have step {x y : Ω} (h : G.Adj x y) (hm : x ∈ (path y).support) : p y = p x + f x y := by
    simp only [p, hT.isAcyclic.path_concat (hp x) (hp y) h hm, SimpleGraph.Walk.darts_concat,
      List.concat_eq_append, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, weight]
  refine ⟨p, fun {x y} h => ?_⟩
  by_cases hm : x ∈ (path y).support
  · linarith [step h hm]
  · have hm' := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp x) (hp y) h hm
    linarith [step h.symm hm', hf x y]

omit [Fintype Ω] [DecidableEq Ω] in
private lemma sum_gradient {G : SimpleGraph Ω} {f : Ω → Ω → ℝ} {p : Ω → ℝ}
    (hp : ∀ ⦃x y⦄, G.Adj x y → f x y = p y - p x) {x y : Ω} (w : G.Walk x y) :
    (w.darts.map fun d => f d.fst d.snd).sum = p y - p x := by
  induction w with
  | nil => simp
  | cons h w ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    rw [hp h]
    abel

omit [Fintype Ω] [Fintype ι] in
private lemma increment_reverse (M : SchnakenbergNetwork Ω ι) (l : ι) {x y : Ω} (h : x ≠ y) :
    M.increment l y x = -M.increment l x y := by
  have hpair : (x, y) ≠ (y, x) := fun e => h (congrArg Prod.fst e)
  unfold SchnakenbergNetwork.increment
  split_ifs <;> grind

-- On an oriented chord the sum of increments picks out just that chord's coefficient.
omit [Fintype Ω] in
private lemma chord_sum (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (g : ι → ℝ) (l : ι)
    {x y : Ω} (hc : M.chord l = (x, y)) : (∑ k, g k * M.increment k x y) = g l := by
  classical
  have h := hM.chord_pos l
  rw [hc] at h
  have hu := hM.chord_unique x y h.1 h.2.1 h.2.2
  have onlyChord {k : ι} {b : Bool} (hk : M.chord k = (if b then (x, y) else (y, x))) : k = l :=
    congrArg Prod.fst (hu.unique (y₁ := (k, b)) (y₂ := (l, true)) hk hc)
  rw [Finset.sum_eq_single l]
  · simp [SchnakenbergNetwork.increment, hc]
  · intro k _ hkl
    have hf : M.chord k ≠ (x, y) := fun e => hkl (onlyChord (b := true) e)
    have hr : M.chord k ≠ (y, x) := fun e => hkl (onlyChord (b := false) e)
    simp [SchnakenbergNetwork.increment, hf, hr]
  · simp

-- The log rate ratio splits into a tree potential difference and the signed chord affinity.
omit [Fintype Ω] in
private lemma rate_decomposition (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) :
    ∃ p : Ω → ℝ, ∀ x y, x ≠ y → 0 < M.W x y →
      Real.log (M.W x y / M.W y x) =
        p y - p x + ∑ l, M.affinity hM.isTree l * M.increment l x y := by
  let f (x y : Ω) := Real.log (M.W x y / M.W y x)
  have hf (x y : Ω) : f y x = -f x y := by simp [f, ← Real.log_inv]
  obtain ⟨p, hp⟩ := tree_potential hM.isTree hM.isTree.connected.nonempty.some f hf
  let A := M.affinity hM.isTree
  have chord {x y : Ω} {l : ι} (hc : M.chord l = (x, y)) :
      f x y = p y - p x + ∑ k, A k * M.increment k x y := by
    have ha (k : ι) : A k = f (M.chord k).1 (M.chord k).2 +
        (p (M.chord k).1 - p (M.chord k).2) :=
      congrArg (f (M.chord k).1 (M.chord k).2 + ·) (sum_gradient hp (M.treePath hM.isTree _ _))
    rw [chord_sum M hM A l hc, ha, hc]
    dsimp only
    ring
  refine ⟨p, fun x y hxy hW => ?_⟩
  change f x y = p y - p x + ∑ k, A k * M.increment k x y
  by_cases ht : M.T.Adj x y
  · have noChord {i j : Ω} (hij : M.T.Adj i j) (k : ι) : M.chord k ≠ (i, j) := by
      intro hk
      have hn := (hM.chord_pos k).2.2
      exact hn (hk ▸ hij)
    simp [hp ht, SchnakenbergNetwork.increment, noChord ht, noChord ht.symm]
  · obtain ⟨⟨l, b⟩, hb, _⟩ := hM.chord_unique x y hxy hW ht
    cases b with
    | true => exact chord hb
    | false =>
      have he := chord hb
      rw [hf x y] at he
      simp_rw [increment_reverse M _ hxy, mul_neg, Finset.sum_neg_distrib] at he
      linarith

-- Exponentiating the rate decomposition gives a diagonal intertwiner with the transpose.
private lemma tilted_gauge (M : SchnakenbergNetwork Ω ι) (hM : M.Valid) (lam : ι → ℝ) :
    ∃ d : Ω → ℝ, (∀ i, 0 < d i) ∧ ∀ i j,
      M.tilted (fun l => M.affinity hM.isTree l - lam l) i j * d j = d i * M.tilted lam j i := by
  obtain ⟨p, hp⟩ := rate_decomposition M hM
  refine ⟨fun i => Real.exp (p i), fun i => Real.exp_pos _, fun i j => ?_⟩
  by_cases hij : i = j
  · subst j
    simp [SchnakenbergNetwork.tilted, mul_comm]
  simp only [SchnakenbergNetwork.tilted, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  by_cases hW : 0 < M.W j i
  · have hW' := (hM.pos_iff j i (Ne.symm hij)).mp hW
    have hratio := hp j i (Ne.symm hij) hW
    rw [Real.log_div hW.ne' hW'.ne'] at hratio
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    simp (disch := positivity) only [Real.log_mul, Real.log_exp, sub_mul, Finset.sum_sub_distrib,
      increment_reverse M _ (Ne.symm hij), mul_neg, Finset.sum_neg_distrib, neg_neg]
    linarith
  · have hz := le_antisymm (le_of_not_gt hW) (hM.nonneg j i)
    have hz' := le_antisymm (le_of_not_gt (hW ∘ (hM.pos_iff j i (Ne.symm hij)).mpr)) (hM.nonneg i j)
    simp [hz, hz']

-- The same diagonal scaling takes a left eigenvector to a right eigenvector of the other tilt.
omit [DecidableEq Ω] in
private lemma transfer_eigenvector {A B : Matrix Ω Ω ℝ} {d u : Ω → ℝ} {r : ℝ}
    (h : ∀ i j, B i j * d j = d i * A j i) (hu : u ᵥ* A = r • u) :
    B *ᵥ (fun i => d i * u i) = r • (fun i => d i * u i) := by
  funext i
  calc
    (B *ᵥ (fun j => d j * u j)) i = ∑ j, d i * (u j * A j i) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, h]
      ring
    _ = d i * (u ᵥ* A) i := (Finset.mul_sum ..).symm
    _ = _ := by rw [hu]; simp [mul_left_comm]

/-- **Existence and symmetry of the current generating function** (Andrieux and Gaspard 2007,
equation (39) of arXiv:cond-mat/0512254): for a valid Schnakenberg network on a finite nonempty
state space with tree `T` (rates nonnegative, a jump allowed iff its reverse is, `T` a spanning tree
of allowed jumps, chords listing the remaining allowed edges once each) and every real `λ`, there is
`q` such that `-(1/t) ln E_{ω₀}[exp(-∑_l λ_l G_l(t))] → q` as `t → ∞` for every initial state `ω₀`;
and `Q(λ) = Q(𝒜 - λ)`, where `𝒜_l` is the affinity of the fundamental cycle of chord `l`.

Source: Andrieux and Gaspard (2007), arXiv:cond-mat/0512254, equation (39). -/
public theorem Q_symm [Nonempty Ω] (M : SchnakenbergNetwork Ω ι) (hM : M.Valid)
    (lam : ι → ℝ) :
    (∃ q : ℝ, ∀ ω₀, Tendsto (fun t : ℝ => -(1 / t) * Real.log (M.genFun lam t ω₀)) atTop
        (𝓝 q)) ∧
      ∀ ω₀, M.Q ω₀ lam = M.Q ω₀ (fun l => M.affinity hM.isTree l - lam l) := by
  obtain ⟨r, u, v, hu, hv, hLv, huL⟩ :=
    (tilted_irreducible M hM lam).exists_perron (tilted_nonneg M hM lam)
  have ht := current_limit M hM lam hv hLv
  refine ⟨⟨-r, ht⟩, fun ω₀ => ?_⟩
  obtain ⟨d, hd, hg⟩ := tilted_gauge M hM lam
  have ht' := current_limit M hM _ (fun i => mul_pos (hd i) (hu i)) (transfer_eigenvector hg huL)
  exact (ht ω₀).limUnder_eq.trans (ht' ω₀).limUnder_eq.symm

end WantedExt.Biology.Biophysics.CurrentFluctuationTheoremWanted
