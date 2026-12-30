/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs
public import Mathlib.SetTheory.Cardinal.Continuum
public import MathlibExt.Probability.ProductBondPercolation

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic.Ring

/-!
# Ends of infinite bond percolation clusters

`nonuniquenessClusterEnds_holds` gives continuum many ends almost surely for each infinite
cluster on an infinite connected locally finite quasi-transitive graph when the density
lies strictly between the critical and uniqueness thresholds.

The proof couples two densities in this interval by adding independent open edges.
A finite exploration first finds an infinite cluster at the lower density inside each
infinite cluster at the higher density. A second exploration shows how to separate
two infinite branches by closing finitely many edges. This splitting property persists
after any finite deletion, so infinite binary sequences give distinct ends.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record UM-10000085, CC BY 4.0).


## Attribution
Source: I. Benjamini and O. Schramm, Percolation beyond ℤ^d, many questions and a few answers,
Electron. Comm. Probab. 1 (1996), 71-82, Conjecture 5. UnsolvedMath record UM-10000085
(`AMR-099-0085`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Probability.NonuniquenessClusterEndsAMR99Problem0085Wanted

open MeasureTheory MathlibExt.Probability.ProductBondPercolation

/-- `G` is quasi-transitive (Benjamini–Schramm's "almost transitive"): its automorphism group acts
on the vertices with finitely many orbits, i.e. some finite set of vertices meets every orbit. -/
def IsQuasiTransitive {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ F : Finset V, ∀ v : V, ∃ φ : G ≃g G, ∃ u ∈ F, φ u = v

/-- In the bond configuration `ω` there is exactly one infinite open cluster. -/
def UniqueInfiniteCluster {V : Type} (G : SimpleGraph V) (ω : Sym2 V → Bool) : Prop :=
  ∃ x : V, (gcluster G ω x).Infinite ∧
    ∀ y : V, (gcluster G ω y).Infinite → gcluster G ω y = gcluster G ω x

/-- The uniqueness threshold `p_u(G)` of Bernoulli bond percolation: the infimum of the densities
`p ∈ [0, 1]` at which the bond law gives the set of configurations with exactly one infinite open
cluster mass `1` (with `1` inserted, as in `criticalProb`, so that the value lies in `[0, 1]`). The
law is applied to that set as an outer measure: when `V` is uncountable the set need not be
measurable. -/
noncomputable def bondUniquenessThreshold {V : Type} (G : SimpleGraph V) : ℝ :=
  sInf (insert 1 {p : ℝ | ∃ hp0 : 0 ≤ p, ∃ hp1 : p ≤ 1,
    gbernoulliLaw (V := V) p hp0 hp1 {ω | UniqueInfiniteCluster G ω} = 1})

/-- The ends of the open cluster of `x` in the configuration `ω`: Mathlib's ends (consistent choices
of a component of the complement of every finite vertex set, Benjamini–Schramm's Definition 1) of
the cluster, viewed as the subgraph of the open subgraph induced on the cluster. -/
def clusterEnds {V : Type} (G : SimpleGraph V) (ω : Sym2 V → Bool) (x : V) :=
  ((openSubgraph G ω).induce (gcluster G ω x)).end

/-- Häggström–Peres–Schonmann, Theorem 1.6 (at a fixed density): for Bernoulli(`p`) bond percolation
on an infinite, connected, locally finite, quasi-transitive graph with `p_c < p < p_u`, almost
surely every infinite open cluster has exactly `2^ℵ₀` ends. -/
def nonuniquenessClusterEnds : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V), Infinite V → G.Connected →
    (∀ v : V, (G.neighborSet v).Finite) → IsQuasiTransitive G →
      ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1), criticalProb G < p → p < bondUniquenessThreshold G →
        ∀ᵐ ω ∂(gbernoulliLaw (V := V) p hp0 hp1), ∀ x : V, (gcluster G ω x).Infinite →
          Cardinal.mk (clusterEnds G ω x) = Cardinal.continuum

open SimpleGraph Set Filter ProbabilityTheory
open scoped ENNReal Cardinal

noncomputable section

variable {V : Type}

private abbrev Ω (V : Type) := Sym2 V → Bool

private def cut (w : Ω V) (s : Finset (Sym2 V)) : Ω V := by
  classical
  exact fun e ↦ if e ∈ s then false else w e

private lemma edge {G : SimpleGraph V} {w : Ω V} {a b : V} :
    (openSubgraph G w).Adj a b ↔ G.Adj a b ∧ w s(a, b) = true :=
  ⟨fun h ↦ ⟨h.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1.ne⟩, h.1⟩⟩

private lemma cut_edge {G : SimpleGraph V} {w : Ω V} {s : Finset (Sym2 V)} {a b : V} :
    (openSubgraph G (cut w s)).Adj a b ↔ (openSubgraph G w).Adj a b ∧ s(a, b) ∉ s := by
  classical
  by_cases h : s(a, b) ∈ s <;> simp [edge, cut, h]

private lemma cut_le (G : SimpleGraph V) (w : Ω V) (s : Finset (Sym2 V)) :
    openSubgraph G (cut w s) ≤ openSubgraph G w :=
  fun _ _ e ↦ (cut_edge.mp e).1

private lemma propagate {H : SimpleGraph V} {a b : V} (hab : H.Reachable a b)
    {P : V → Prop} (ha : P a) (step : ∀ u v, P u → H.Adj u v → P v) : P b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons e p ih => exact ih (step _ _ ha e)

private lemma subcl {G : SimpleGraph V} {u w : Ω V} {x y : V}
    (h : openSubgraph G u ≤ openSubgraph G w) (hy : y ∈ gcluster G w x) :
    gcluster G u y ⊆ gcluster G w x :=
  fun _ hz ↦ Reachable.trans hy (Reachable.mono h hz)

private def Splits (G : SimpleGraph V) (w : Ω V) (x : V) : Prop :=
  ∃ (s : Finset (Sym2 V)) (a b : V), a ∈ gcluster G w x ∧ b ∈ gcluster G w x ∧
    (gcluster G (cut w s) a).Infinite ∧ (gcluster G (cut w s) b).Infinite ∧
    b ∉ gcluster G (cut w s) a

private lemma ends_upper [Countable V] (H : SimpleGraph V) : #(H.end) ≤ 𝔠 := by
  let f : H.end → Set (Finset V × V) :=
    fun e ↦ {p | p.2 ∈ (e.1 (Opposite.op p.1) : H.ComponentCompl p.1).supp}
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    funext K
    obtain ⟨v, hv, hmk⟩ := (a.1 K : H.ComponentCompl K.unop).exists_eq_mk
    have mem : (K.unop, v) ∈ f a := ComponentCompl.mem_supp_iff.mpr ⟨hv, hmk⟩
    rw [h] at mem
    obtain ⟨_, hg⟩ := ComponentCompl.mem_supp_iff.mp
      (show v ∈ (b.1 K : H.ComponentCompl K.unop).supp from mem)
    exact hmk.symm.trans hg
  apply (Cardinal.mk_le_of_injective inj).trans
  rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
  exact Cardinal.power_le_power_left (by simp) Cardinal.mk_le_aleph0

-- At each level, choose one of two separated descendants according to a bit.
-- A further split lets us avoid the next vertex in the enumeration. Eventually each
-- branch stays in a single component outside any given finite set.
private lemma ends_lower [Countable V] (G : SimpleGraph V) (w : Ω V) (x : V)
    (hx : (gcluster G w x).Infinite)
    (hs : ∀ s : Finset (Sym2 V), ∀ y, (gcluster G (cut w s) y).Infinite →
      Splits G (cut w s) y) : 𝔠 ≤ #(clusterEnds G w x) := by
  classical
  let C := gcluster G w x
  let H := (openSubgraph G w).induce C
  let N := {p : Finset (Sym2 V) × V //
    (gcluster G (cut w p.1) p.2).Infinite ∧ gcluster G (cut w p.1) p.2 ⊆ C}
  let A : N → Set V := fun i ↦ gcluster G (cut w i.val.1) i.val.2
  have branch (i : N) : ∃ f : Bool → N, (∀ b, A (f b) ⊆ A i) ∧
      ∀ a b, a ≠ b → ∀ u ∈ A (f a), ∀ v ∈ A (f b),
        ¬ (openSubgraph G (cut w (f a).val.1)).Reachable u v := by
    obtain ⟨t, a, b, ha, hb, ia, ib, d⟩ := hs _ _ i.property.1
    have e : cut (cut w i.val.1) t = cut w (i.val.1 ∪ t) := by
      ext z
      simp only [cut, Finset.mem_union]
      split_ifs <;> tauto
    rw [e] at ia ib d
    have le := cut_le G (cut w i.val.1) t
    rw [e] at le
    have sa := subcl le ha
    have sb := subcl le hb
    let l : N := ⟨(_, a), ia, sa.trans i.property.2⟩
    let r : N := ⟨(_, b), ib, sb.trans i.property.2⟩
    refine ⟨fun z ↦ if z then l else r, ?_, ?_⟩
    · rintro (_ | _)
      · exact sb
      · exact sa
    rintro (_ | _) (_ | _) h u hu v hv hreach
    · exact h rfl
    · exact d (Reachable.trans hv (hreach.symm.trans (Reachable.symm hu)))
    · exact d (Reachable.trans hu (hreach.trans (Reachable.symm hv)))
    · exact h rfl
  choose next sub sep using branch
  have avoid (i : N) (v : V) : ∃ j : N, A j ⊆ A i ∧ v ∉ A j := by
    by_cases h : v ∈ A (next i true)
    · exact ⟨_, sub i false, fun hv ↦ sep i true false (by decide) v h v hv (.refl v)⟩
    exact ⟨_, sub i true, h⟩
  choose skip smaller misses using avoid
  have instLocalAuto1 : Nonempty V := ⟨x⟩
  obtain ⟨enum, onto⟩ := exists_surjective_nat V
  have emp : cut w ∅ = w := by ext; simp [cut]
  let root : N := ⟨(∅, x), by simp [emp, hx, C]⟩
  let path (b : ℕ → Bool) : ℕ → N :=
    Nat.rec root fun n i ↦ skip (next i (b n)) (enum n)
  let B (b : ℕ → Bool) (n : ℕ) := A (path b n)
  have mono (b) : Antitone (B b) :=
    antitone_nat_of_succ_le fun n ↦ (smaller _ _).trans (sub _ _)
  let pt (b) (n) : C := ⟨(path b n).val.2, (path b n).property.2 (self_mem_gcluster ..)⟩
  have inside (b) (n) : (pt b n).val ∈ B b n := self_mem_gcluster ..
  have away (b) (K : Finset C) : ∀ᶠ n in atTop, ∀ v ∈ K, v.val ∉ B b n := by
    apply K.finite_toSet.eventually_all.mpr
    intro v _
    obtain ⟨m, he⟩ := onto v.val
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn hv
    exact misses _ (enum m) (he.symm ▸ mono b hn hv)
  have same (b) (K : Finset C) (n) (hn : ∀ v ∈ K, v.val ∉ B b n) :
      ∃ D : H.ComponentCompl K, ∀ v : C, v.val ∈ B b n →
        ∃ h : v ∉ (K : Set C), H.componentComplMk h = D := by
    have out (v : C) (hv : v.val ∈ B b n) : v ∉ (K : Set C) := fun h ↦ hn v h hv
    let D := H.componentComplMk (out _ (inside b n))
    refine ⟨D, fun v hv ↦ ?_⟩
    let P (y : V) := ∃ z : C, z.val = y ∧
      ∃ h : z ∉ (K : Set C), H.componentComplMk h = D
    have pa : P (pt b n).val := ⟨_, rfl, _, rfl⟩
    have step (u y) (hu : P u) (e : (openSubgraph G (cut w (path b n).val.1)).Adj u y)
        (hr : u ∈ B b n) : P y := by
      obtain ⟨z, rfl, hz, eq⟩ := hu
      have hy : y ∈ B b n := Reachable.trans hr e.reachable
      let t : C := ⟨y, (path b n).property.2 hy⟩
      exact ⟨t, rfl, out t hy, (H.componentComplMk_eq_of_adj hz (out t hy)
        (cut_le G w _ e)).symm.trans eq⟩
    have hit : P v.val ∧ v.val ∈ B b n :=
      propagate (H := openSubgraph G (cut w (path b n).val.1)) (a := (pt b n).val)
        (b := v.val) hv (P := fun u ↦ P u ∧ u ∈ B b n) ⟨pa, inside b n⟩
        fun u y h e ↦ ⟨step u y h.1 e h.2, Reachable.trans h.2 e.reachable⟩
    obtain ⟨z, hz, h⟩ := hit.1
    obtain rfl : z = v := Subtype.ext hz
    exact h
  have stable (b) (K : Finset C) : ∃ D : H.ComponentCompl K,
      ∀ᶠ n in atTop, ∃ h : pt b n ∉ (K : Set C), H.componentComplMk h = D := by
    obtain ⟨m, hm⟩ := (away b K).exists
    obtain ⟨D, hd⟩ := same b K m hm
    exact ⟨D, (eventually_ge_atTop m).mono fun n hn ↦ hd _ (mono b hn (inside b n))⟩
  choose D hd using stable
  let E (b) : H.end := ⟨fun K ↦ D b K.unop, by
    intro K L h
    obtain ⟨n, ⟨hk, ek⟩, hl, el⟩ := ((hd b K.unop).and (hd b L.unop)).exists
    change ComponentCompl.hom (show (L.unop : Set C) ⊆ K.unop from
      CategoryTheory.le_of_op_hom h) (D b K.unop) = D b L.unop
    rw [← ek, ComponentCompl.hom_mk]
    exact el⟩
  have inj : Function.Injective E := by
    intro b c eq
    have step (n) (hp : path b n = path c n) : b n = c n := by
      by_contra ne
      let s := (next (path b n) (b n)).val.1
      let K := ((s.biUnion Sym2.toFinset).subtype (· ∈ C))
      have he : D b K = D c K := congrArg (fun e : H.end ↦ e.1 (Opposite.op K)) eq
      obtain ⟨m, hm, ⟨hb, eb⟩, hc, ec⟩ :=
        ((eventually_ge_atTop (n + 1)).and ((hd b K).and (hd c K))).exists
      have u := smaller (next (path b n) (b n)) (enum n) (mono b hm (inside b m))
      have v := smaller (next (path c n) (c n)) (enum n) (mono c hm (inside c m))
      rw [← hp] at v
      apply sep _ _ _ ne _ u _ v
      let f : (H.induce (K : Set C)ᶜ) →g openSubgraph G (cut w s) :=
        { toFun := fun z ↦ z.val.val
          map_rel' := by
            intro a d e
            refine cut_edge.mpr ⟨e, fun h ↦ a.property ?_⟩
            exact Finset.mem_subtype.mpr (Finset.mem_biUnion.mpr
              ⟨_, h, by simp⟩) }
      exact (ConnectedComponent.exact (G := H.induce (K : Set C)ᶜ)
        (v := ⟨pt b m, hb⟩) (w := ⟨pt c m, hc⟩) (eb.trans (he.trans ec.symm))).map f
    have paths (n) : path b n = path c n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change skip (next (path b n) (b n)) _ = skip (next (path c n) (c n)) _
        rw [step n ih, ih]
    exact funext fun n ↦ step n (paths n)
  have h := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool,
    Cardinal.mk_nat, Cardinal.two_power_aleph0] at h
  exact h

section Trials

variable {I J : Type}

private def Reads (S : Set I) (A : Set (I → Bool)) : Prop :=
  ∀ ⦃w z⦄, w ∈ A → EqOn w z S → z ∈ A

private lemma Reads.iff {S : Set I} {A : Set (I → Bool)} (h : Reads S A)
    {w z} (he : EqOn w z S) : w ∈ A ↔ z ∈ A :=
  ⟨fun hw ↦ h hw he, fun hz ↦ h hz he.symm⟩

private lemma factor (m : I → Measure Bool) [∀ i, IsProbabilityMeasure (m i)]
    {S : Set I} {A B : Set (I → Bool)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ra : Reads S A) (rb : Reads Sᶜ B) :
    Measure.infinitePi m (A ∩ B) = Measure.infinitePi m A * Measure.infinitePi m B := by
  classical
  have ind := iIndepFun_infinitePi (P := m) (X := fun _ z ↦ z) (by fun_prop)
  let pad (T : Set I) (y : T → Bool) := fun i ↦ if h : i ∈ T then y ⟨i, h⟩ else false
  have mp (T : Set I) : Measurable (pad T) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ T
    · simpa [pad, hi] using measurable_pi_apply (X := fun _ : T ↦ Bool) (⟨i, hi⟩ : T)
    · simp [pad, hi]
  have cancel {T : Set I} {D} (r : Reads T D) :
      (fun w : I → Bool ↦ fun i : T ↦ w i) ⁻¹' (pad T ⁻¹' D) = D := by
    ext w
    exact r.iff fun i hi ↦ by simp [pad, hi]
  have pair := ind.indepFun_set S Sᶜ disjoint_compl_right (fun i ↦ measurable_pi_apply i)
  have h := pair.measure_inter_preimage_eq_mul _ _ (ha.preimage (mp S)) (hb.preimage (mp Sᶜ))
  rwa [cancel ra, cancel rb] at h

-- Use the first applicable event in a countable cover. On that event the inspected
-- coordinates determine which events apply, so disjointing preserves the cost bound.
private lemma trials [Countable J] {μ : Measure (I → Bool)} {X Y : Set (I → Bool)}
    (hy : MeasurableSet Y) (c : ℝ≥0∞) (A : J → Set (I → Bool)) (S : J → Set I)
    (ma : ∀ j, MeasurableSet (A j)) (cover : X ≤ᵐ[μ] ⋃ j, A j)
    (stable : ∀ i w z, w ∈ A i → EqOn w z (S i) → ∀ j, w ∈ A j ↔ z ∈ A j)
    (cost : ∀ i D, D.Nonempty → MeasurableSet D → D ⊆ A i → Reads (S i) D →
      μ D * c ≤ μ (D ∩ Y)) : μ X * c ≤ μ Y := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
    have := measure_mono_ae cover
    simp at this
    simp [this]
  | inr h =>
    obtain ⟨f, hf⟩ := exists_surjective_nat J
    let U := A ∘ f
    let D := disjointed U
    have md : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed fun n ↦ ma (f n)
    have dj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed U
    have le (n) : μ (D n) * c ≤ μ (D n ∩ Y) := by
      rcases (D n).eq_empty_or_nonempty with e | ne
      · simp [e]
      refine cost (f n) _ ne (md n) (disjointed_le U n) ?_
      intro w z hw eq
      have he := stable (f n) w z (disjointed_le U n hw) eq
      simp only [D, disjointed_eq_inter_compl, mem_inter_iff, mem_iInter, mem_compl_iff,
        U, Function.comp_apply, ← he] at hw ⊢
      exact hw
    have hX : μ X ≤ μ (⋃ n, D n) := by
      rw [show (⋃ n, D n) = ⋃ j, A j from iUnion_disjointed.trans (hf.iUnion_comp A)]
      exact measure_mono_ae cover
    refine (mul_le_mul_left hX c).trans ?_
    rw [measure_iUnion dj md, ← ENNReal.tsum_mul_right]
    apply (tsum_le_tsum le).trans
    rw [← measure_iUnion (f := fun n ↦ D n ∩ Y)
      (fun i j hij ↦ (dj hij).mono inter_subset_left inter_subset_left)
      (fun n ↦ (md n).inter hy)]
    exact measure_mono (iUnion_subset fun _ ↦ inter_subset_right)

-- Approximate a positive event by a cylinder with arbitrarily small relative error.
private lemma dense {μ : Measure (I → Bool)} [IsProbabilityMeasure μ]
    {B : Set (I → Bool)} (mb : MeasurableSet B) (pos : μ B ≠ 0)
    {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ (F : Finset I) (D : Set (I → Bool)), MeasurableSet D ∧ Reads F D ∧
      μ (D \ B) < μ (D ∩ B) * c := by
  have half := ENNReal.half_pos pos
  obtain ⟨D, hd, diff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) isSetRing_measurableCylinders
    (by
      refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
      · simpa using univ_mem_measurableCylinders (fun _ : I ↦ Bool)
      · simp) generateFrom_measurableCylinders.symm mb
    (lt_min half (ENNReal.mul_pos half.ne' hc.ne'))
  obtain ⟨F, T, mt, rfl⟩ := (mem_measurableCylinders D).mp hd
  have md : MeasurableSet (cylinder (α := fun _ : I ↦ Bool) F T) :=
    MeasurableSet.cylinder F mt
  refine ⟨F, _, md, ?_, ?_⟩
  · intro w z hw eq
    change F.restrict w ∈ T at hw
    change F.restrict z ∈ T
    rwa [show F.restrict z = F.restrict w from funext fun i ↦ (eq i.property).symm]
  have h1 := (measure_mono (μ := μ) (s := B \ cylinder F T)
    (subset_union_right (s := cylinder F T \ B))).trans_lt (lt_min_iff.mp diff).1
  have h2 : μ B / 2 ≤ μ (cylinder F T ∩ B) := by
    rw [inter_comm]
    by_contra! lt
    have h := ENNReal.add_lt_add h1 lt
    rw [measure_sdiff_add_inter _ md, ENNReal.add_halves] at h
    exact lt_irrefl _ h
  exact lt_of_lt_of_le ((measure_mono subset_union_left).trans_lt
    (lt_min_iff.mp diff).2) (by gcongr)

private lemma allM {X : Type} [MeasurableSpace X] {ι : Sort*} [Countable ι]
    {P : X → ι → Prop} (h : ∀ i, MeasurableSet {w | P w i}) :
    MeasurableSet {w | ∀ i, P w i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

private lemma exM {X : Type} [MeasurableSpace X] {ι : Sort*} [Countable ι]
    {P : X → ι → Prop} (h : ∀ i, MeasurableSet {w | P w i}) :
    MeasurableSet {w | ∃ i, P w i} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

private lemma bothM {X : Type} [MeasurableSpace X] {P Q : X → Prop}
    (h : MeasurableSet {w | P w}) (g : MeasurableSet {w | Q w}) :
    MeasurableSet {w | P w ∧ Q w} := h.inter g

end Trials

variable {G : SimpleGraph V}

private lemma witness {w : Ω V} {x y : V} (h : y ∈ gcluster G w x) :
    ∃ s : Finset (Sym2 V), ∀ z : Ω V, (∀ e ∈ s, w e = true → z e = true) →
      y ∈ gcluster G z x := by
  classical
  apply propagate (H := openSubgraph G w) (a := x) (b := y) h
    (P := fun v ↦ ∃ s : Finset (Sym2 V), ∀ z : Ω V,
      (∀ e ∈ s, w e = true → z e = true) → v ∈ gcluster G z x)
  · exact ⟨∅, fun _ _ ↦ self_mem_gcluster ..⟩
  rintro a b ⟨s, hs⟩ e
  refine ⟨insert s(a, b) s, fun z hz ↦ Reachable.trans
    (hs z fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)) ?_⟩
  exact (edge.mpr ⟨(edge.mp e).1, hz _ (Finset.mem_insert_self ..) (edge.mp e).2⟩).reachable

section Events

variable [Countable V] {X : Type} [MeasurableSpace X]

private lemma reachM (G : SimpleGraph V) {f : X → Ω V} (mf : Measurable f) (x y : V) :
    MeasurableSet {z | y ∈ gcluster G (f z) x} := by
  classical
  let U (s : Finset (Sym2 V)) := {z | ∀ e ∈ s, f z e = true}
  let P (s : Finset (Sym2 V)) := ∀ w : Ω V, (∀ e ∈ s, w e = true) → y ∈ gcluster G w x
  have eq : {z | y ∈ gcluster G (f z) x} = {z | ∃ s, P s ∧ z ∈ U s} := by
    ext z
    constructor
    · intro h
      obtain ⟨s, hs⟩ := witness (w := f z) (G := G) (x := x) (y := y) h
      exact ⟨s.filter (fun e ↦ f z e = true), fun w hw ↦
        hs w fun e he h' ↦ hw e (Finset.mem_filter.mpr ⟨he, h'⟩),
        fun _ he ↦ (Finset.mem_filter.mp he).2⟩
    · rintro ⟨_, hp, hu⟩
      exact hp _ hu
  rw [eq]
  refine exM fun s ↦ bothM (.const _) ?_
  change MeasurableSet {z | ∀ e ∈ s, f z e = true}
  exact allM fun i ↦ allM fun _ ↦
    ((measurable_pi_apply i).comp mf) (measurableSet_singleton true)

private lemma infM (G : SimpleGraph V) {f : X → Ω V} (mf : Measurable f) (x : V) :
    MeasurableSet {z | (gcluster G (f z) x).Infinite} := by
  have eq : {z | (gcluster G (f z) x).Infinite} =
      {z | ∀ s : Finset V, ∃ v, v ∈ gcluster G (f z) x ∧ v ∉ s} := by
    ext z
    exact ⟨fun h s ↦ Set.Infinite.exists_notMem_finset h s, fun h fin ↦ by
      obtain ⟨v, hv, out⟩ := h fin.toFinset
      exact out (fin.mem_toFinset.mpr hv)⟩
  rw [eq]
  exact allM fun _ ↦ exM fun v ↦ bothM (reachM G mf x v) (.const _)

omit [Countable V] in
private lemma cutM (s : Finset (Sym2 V)) : Measurable (fun w : Ω V ↦ cut w s) := by
  classical
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i ∈ s <;> simp [cut, h, measurable_pi_apply]

private lemma splitM (G : SimpleGraph V) {f : X → Ω V} (mf : Measurable f) (x : V) :
    MeasurableSet {z | Splits G (f z) x} :=
  exM fun s ↦ exM fun a ↦ exM fun b ↦ bothM (reachM G mf x a) <|
    bothM (reachM G mf x b) <| bothM (infM G ((cutM s).comp mf) a) <|
      bothM (infM G ((cutM s).comp mf) b) (reachM G ((cutM s).comp mf) a b).compl

end Events

private abbrev coin (p : unitInterval) := bernoulliMeasure true false p

private abbrev law (V : Type) (p : unitInterval) : Measure (Ω V) :=
  Measure.infinitePi fun _ ↦ coin p

private lemma coin_yes (p : unitInterval) : coin p {true} = (unitInterval.toNNReal p : ℝ≥0∞) := by
  simp [coin]

private lemma shift (φ : G ≃g G) (p : unitInterval) :
    MeasurePreserving (fun w : Ω V ↦ w ∘ Sym2.map φ) (law V p) (law V p) :=
  ⟨measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ coin p)
      (Sym2.map.injective φ.injective)⟩

private lemma shifted (φ : G ≃g G) (w : Ω V) (x y : V) :
    y ∈ gcluster G (w ∘ Sym2.map φ) x ↔ φ y ∈ gcluster G w (φ x) := by
  let f : openSubgraph G (w ∘ Sym2.map φ) ≃g openSubgraph G w :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        change (openSubgraph G w).Adj (φ a) (φ b) ↔ _
        rw [edge, edge, φ.map_adj_iff]
        rfl }
  refine ⟨fun h ↦ Reachable.map f.toHom h, fun h ↦ ?_⟩
  change (openSubgraph G w).Reachable (f x) (f y) at h
  simpa [gcluster] using h.map f.symm.toHom

private lemma shiftInf (φ : G ≃g G) (w : Ω V) (x : V) :
    (gcluster G (w ∘ Sym2.map φ) x).Infinite ↔ (gcluster G w (φ x)).Infinite := by
  have e : gcluster G w (φ x) = φ '' gcluster G (w ∘ Sym2.map φ) x := by
    ext y
    obtain ⟨z, rfl⟩ := φ.surjective y
    rw [φ.injective.mem_set_image, shifted]
  rw [e, infinite_image_iff φ.injective.injOn]

private lemma nearFinite (hc : G.Connected) (hl : ∀ v, (G.neighborSet v).Finite)
    (F : Finset V) (a b : V) :
    {v | ∃ φ : G ≃g G, φ a ∈ F ∧ φ b = v}.Finite := by
  apply propagate (hc a b) (P := fun u ↦ {v | ∃ φ : G ≃g G, φ a ∈ F ∧ φ u = v}.Finite)
  · exact F.finite_toSet.subset fun _ ⟨_, h, e⟩ ↦ e ▸ h
  intro u v hu e
  apply (hu.biUnion (fun w _ ↦ hl w)).subset
  rintro _ ⟨φ, h, rfl⟩
  exact mem_biUnion ⟨φ, h, rfl⟩ (φ.map_adj_iff.mpr e)

private lemma far [Infinite V] (hc : G.Connected) (hl : ∀ v, (G.neighborSet v).Finite)
    (ht : IsQuasiTransitive G) (A F : Finset V) :
    ∃ φ : G ≃g G, ∀ a ∈ A, φ a ∉ F := by
  obtain ⟨R, hr⟩ := ht
  have h := A.finite_toSet.biUnion fun a _ ↦
    R.finite_toSet.biUnion fun b _ ↦ nearFinite hc hl F a b
  obtain ⟨v, _, hv⟩ := (Set.infinite_univ (α := V)).exists_notMem_finite h
  obtain ⟨φ, b, hb, he⟩ := hr v
  exact ⟨φ, fun a ha hf ↦ hv (mem_biUnion ha (mem_biUnion hb ⟨φ, hf, he⟩))⟩

open scoped Classical in
private def endsOf (s : Finset (Sym2 V)) : Finset V := s.biUnion Sym2.toFinset

private lemma endpoint {s : Finset (Sym2 V)} {u v : V} (h : s(u, v) ∈ s) :
    u ∈ endsOf s := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_, h, by simp⟩

private lemma allOrNothing [Infinite V] (hc : G.Connected) (hl : ∀ v, (G.neighborSet v).Finite)
    (ht : IsQuasiTransitive G) (p : unitInterval) {A : Set (Ω V)} (ma : MeasurableSet A)
    (inv : ∀ φ : G ≃g G, ∀ w, w ∘ Sym2.map φ ∈ A ↔ w ∈ A)
    (pos : law V p A ≠ 0) : law V p A = 1 := by
  classical
  let μ := law V p
  by_contra h
  have pc : μ Aᶜ ≠ 0 := by
    intro e
    have eq := prob_add_prob_compl (μ := μ) ma
    rw [e, add_zero] at eq
    exact h eq
  obtain ⟨F, D, md, rd, small⟩ := dense ma.compl pc (ENNReal.half_pos pos)
  have pd : μ D ≠ 0 := by
    intro e
    rw [measure_mono_null inter_subset_left e, zero_mul] at small
    exact not_lt_of_ge bot_le small
  obtain ⟨T, hT, diff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) isSetRing_measurableCylinders (by
      refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
      · simpa using univ_mem_measurableCylinders (fun _ : Sym2 V ↦ Bool)
      · simp) generateFrom_measurableCylinders.symm ma
    (ENNReal.mul_pos pd (ENNReal.half_pos pos).ne')
  obtain ⟨s, U, mu, rfl⟩ := (mem_measurableCylinders T).mp hT
  let T := cylinder (α := fun _ : Sym2 V ↦ Bool) s U
  have mt : MeasurableSet T := MeasurableSet.cylinder s mu
  obtain ⟨φ, hf⟩ := far hc hl ht (endsOf s) (endsOf F)
  let g := fun w : Ω V ↦ w ∘ Sym2.map φ
  have mp : MeasurePreserving g μ μ := shift φ p
  have rt : Reads (F : Set (Sym2 V))ᶜ (g ⁻¹' T) := by
    intro w z hw he
    have eq : s.restrict (g w) = s.restrict (g z) := by
      funext i
      apply he
      intro bad
      obtain ⟨i, hi⟩ := i
      induction i using Sym2.inductionOn with
      | _ a b => exact hf a (endpoint hi) (endpoint (v := φ b) bad)
    exact (show s.restrict (g z) ∈ U from eq ▸ (show s.restrict (g w) ∈ U from hw))
  have me : μ (D ∩ g ⁻¹' T) = μ D * μ T := by
    rw [factor (fun _ ↦ coin p) md (mt.preimage mp.measurable) rd rt,
      mp.measure_preimage mt.nullMeasurableSet]
  have sub : D ∩ g ⁻¹' T ⊆ (D \ Aᶜ) ∪ g ⁻¹' (T \ A) := by
    intro w hw
    by_cases ha : w ∈ A
    · exact Or.inl ⟨hw.1, not_not.mpr ha⟩
    exact Or.inr ⟨hw.2, fun e ↦ ha ((inv φ w).mp e)⟩
  have d1 : μ (T \ A) + μ (A \ T) < μ D * (μ A / 2) := by
    rw [← measure_union (by grind) (ma.diff mt)]
    exact diff
  have aux : μ D * μ A ≤ μ (D \ Aᶜ) + (μ (T \ A) + μ (A \ T)) := by
    calc
      _ ≤ μ D * (μ T + μ (A \ T)) :=
        mul_le_mul_right (le_trans (measure_mono (by grind)) (measure_union_le _ _)) _
      _ ≤ _ := by
        rw [mul_add, ← me, ← add_assoc]
        refine add_le_add ((measure_mono sub).trans ((measure_union_le _ _).trans ?_)) ?_
        · rw [mp.measure_preimage (mt.diff ma).nullMeasurableSet]
        · exact mul_le_of_le_one_left' (prob_le_one)
  have hsmall := small.trans_le (mul_le_mul_left (measure_mono inter_subset_left) _)
  have bad := aux.trans_lt (ENNReal.add_lt_add hsmall d1)
  rw [← mul_add, ENNReal.add_halves] at bad
  exact lt_irrefl _ bad

private lemma afterCut {w : Ω V} {x : V} (hx : (gcluster G w x).Infinite)
    (s : Finset (Sym2 V)) :
    ∃ v ∈ gcluster G w x, (gcluster G (cut w s) v).Infinite ∧
      (v = x ∨ ∃ u, s(u, v) ∈ s ∧ (openSubgraph G w).Adj u v) := by
  classical
  let T := (insert x (endsOf s)).filter fun v ↦ v ∈ gcluster G w x ∧
    (v = x ∨ ∃ u, s(u, v) ∈ s ∧ (openSubgraph G w).Adj u v)
  by_contra! h
  have fin : (⋃ v ∈ (T : Set V), gcluster G (cut w s) v).Finite := by
    apply T.finite_toSet.biUnion
    intro v hv
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hv
    exact Set.not_infinite.mp fun hi ↦ by
      have := h v h1 hi
      grind
  apply hx
  apply fin.subset
  intro y hy
  have step : ∀ v ∈ gcluster G w x, ∃ u ∈ T, v ∈ gcluster G (cut w s) u := by
    intro v hv
    apply propagate (H := openSubgraph G w) (a := x) (b := v) hv
      (P := fun a ↦ ∃ u ∈ T, a ∈ gcluster G (cut w s) u)
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., self_mem_gcluster ..,
        Or.inl rfl⟩, self_mem_gcluster ..⟩
    rintro a b ⟨u, hu, ha⟩ e
    by_cases he : s(a, b) ∈ s
    · have hb := subcl (cut_le G w s) (Finset.mem_filter.mp hu).2.1 ha
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (endpoint (v := a) (Sym2.eq_swap ▸ he)), Reachable.trans hb e.reachable,
        Or.inr ⟨a, he, e⟩⟩, self_mem_gcluster ..⟩
    exact ⟨u, hu, Reachable.trans ha (cut_edge.mpr ⟨e, he⟩).reachable⟩
  obtain ⟨u, hu, hmem⟩ := step y hy
  exact mem_biUnion hu hmem

open scoped Classical in
private lemma renew {I : Type} [DecidableEq I] (p : unitInterval) (s : Finset I) (b : Bool)
    (hp : coin p {b} ≠ 0) {A : Set (I → Bool)} (ma : MeasurableSet A)
    (null : Measure.infinitePi (fun _ : I ↦ coin p) A = 0) :
    ∀ᵐ w ∂(Measure.infinitePi fun _ : I ↦ coin p),
      (fun e ↦ if e ∈ s then b else w e) ∉ A := by
  classical
  let f := fun w : I → Bool ↦ fun e ↦ if e ∈ s then b else w e
  have mf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro e
    by_cases h : e ∈ s <;> simp [f, h, measurable_pi_apply]
  let B := (s : Set I).pi fun _ ↦ ({b} : Set Bool)
  have mb : MeasurableSet B := MeasurableSet.pi s.countable_toSet fun _ _ ↦
    measurableSet_singleton _
  have reads : Reads (s : Set I)ᶜ (f ⁻¹' A) := by
    intro w z hw he
    change f z ∈ A
    have : f z = f w := by
      ext i
      by_cases hi : i ∈ s
      · simp [f, hi]
      · simp [f, hi, he hi]
    exact this.symm ▸ (show f w ∈ A from hw)
  have sub : B ∩ f ⁻¹' A ⊆ A := by
    rintro w ⟨h, hw⟩
    have eq : f w = w := by
      funext i
      dsimp [f]
      split_ifs with hi
      · exact (show w i = b from h i hi).symm
      · rfl
    exact eq ▸ (show f w ∈ A from hw)
  have t := measure_mono_null sub null
  rw [factor (fun _ ↦ coin p) mb (ma.preimage mf)
    (fun _ _ h e i hi ↦ by rw [← e hi]; exact h i hi) reads,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)] at t
  have a := (mul_eq_zero.mp t).resolve_left (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hp)
  simpa only [ae_iff, not_not] using! a

private def Percolates (G : SimpleGraph V) (w : Ω V) :=
  ∃ x, (gcluster G w x).Infinite

private def Alone (G : SimpleGraph V) (w : Ω V) :=
  ∃ x, (gcluster G w x).Infinite ∧ ∀ y, (gcluster G w y).Infinite → y ∈ gcluster G w x

private lemma unique_iff (G : SimpleGraph V) (w : Ω V) :
    UniqueInfiniteCluster G w ↔ Alone G w := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, fun y hy ↦ h y hy ▸ self_mem_gcluster G w y⟩
  rintro ⟨x, hx, h⟩
  exact ⟨x, hx, fun y hy ↦ Subset.antisymm (subcl le_rfl (h y hy))
    (subcl le_rfl (Reachable.symm (h y hy)))⟩

private lemma bindFinite (hc : G.Connected) (x : V) (F : Finset V) :
    ∃ s : Finset (Sym2 V), ∀ w : Ω V, (∀ e ∈ s, w e = true) →
      ∀ y ∈ F, y ∈ gcluster G w x := by
  classical
  have hit (y : V) : y ∈ gcluster G (fun _ ↦ true) x :=
    (hc x y).mono fun _ _ e ↦ edge.mpr ⟨e, rfl⟩
  choose s hs using fun y ↦ witness (hit y)
  exact ⟨F.biUnion s, fun w hw y hy ↦ hs y w fun e he _ ↦
    hw e (Finset.mem_biUnion.mpr ⟨y, hy, he⟩)⟩

private def Escapes (G : SimpleGraph V) (w : Ω V) : Prop :=
  ∀ F : Finset V, ∃ x, (gcluster G w x).Infinite ∧ ∀ v ∈ F, v ∉ gcluster G w x

-- If a finite set met every infinite cluster, opening a fixed finite collection
-- of edges would join them all. The zero-one law rules out this positive chance of uniqueness.
private lemma escapes [Countable V] [Infinite V] (hc : G.Connected)
    (hl : ∀ v, (G.neighborSet v).Finite) (ht : IsQuasiTransitive G) (p : unitInterval)
    (hp : coin p {true} ≠ 0) (existsP : law V p {w | Percolates G w} ≠ 0)
    (notU : law V p {w | UniqueInfiniteCluster G w} ≠ 1) :
    ∀ᵐ w ∂law V p, Escapes G w := by
  classical
  have ma : MeasurableSet {w | Alone G w} :=
    exM fun x ↦ bothM (infM G measurable_id x) (allM fun y ↦
      (infM G measurable_id y).imp (reachM G measurable_id x y))
  have transfer (φ : G ≃g G) (w : Ω V) : Alone G (w ∘ Sym2.map φ) → Alone G w := by
    rintro ⟨x, h, k⟩
    refine ⟨φ x, (shiftInf φ w x).mp h, fun y hy ↦ ?_⟩
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact (shifted φ w x v).mp (k v ((shiftInf φ w v).mpr hy))
  have null : law V p {w | Alone G w} = 0 := by
    by_contra h
    apply notU
    simp_rw [unique_iff]
    apply allOrNothing hc hl ht p ma _ h
    intro φ w
    refine ⟨transfer φ w, ?_⟩
    have eq : (w ∘ Sym2.map φ) ∘ Sym2.map φ.symm = w := by
      funext i
      induction i using Sym2.inductionOn with
      | _ a b => simp
    exact fun hw ↦ transfer φ.symm _ (eq.symm ▸ hw)
  have mp : MeasurableSet {w | Percolates G w} := exM fun x ↦ infM G measurable_id x
  have full : law V p {w | Percolates G w} = 1 := by
    apply allOrNothing hc hl ht p mp _ existsP
    intro φ w
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨φ x, (shiftInf φ w x).mp hx⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := φ.surjective x
      exact ⟨y, (shiftInf φ w y).mpr hx⟩
  have live : ∀ᵐ w ∂law V p, Percolates G w := (mem_ae_iff_prob_eq_one mp).mpr full
  apply ae_all_iff.mpr
  intro F
  have instLocalAuto2 : Nonempty V := hc.nonempty
  let x := Classical.arbitrary V
  obtain ⟨s, hs⟩ := bindFinite hc x F
  filter_upwards [live, renew p s true hp ma null] with w h no
  by_contra! cover
  apply no
  let z := fun i ↦ if i ∈ s then true else w i
  have le : openSubgraph G w ≤ openSubgraph G z := by
    intro u v e
    exact edge.mpr ⟨(edge.mp e).1, by simp [z, (edge.mp e).2]⟩
  have incl (a) (ha : (gcluster G w a).Infinite) : a ∈ gcluster G z x := by
    obtain ⟨v, hv, hr⟩ := cover a ha
    exact Reachable.trans (hs z (fun i hi ↦ by simp [z, hi]) v hv)
      (Reachable.mono le (Reachable.symm hr))
  obtain ⟨a, ha⟩ := h
  refine ⟨x, ha.mono (subcl le (incl a ha)), fun y hy ↦ ?_⟩
  obtain ⟨v, hv, hi, _⟩ := afterCut (w := z) hy s
  have small : openSubgraph G (cut z s) ≤ openSubgraph G w := by
    intro u v e
    have t := cut_edge.mp e
    exact edge.mpr ⟨(edge.mp t.1).1, by simpa [z, t.2] using (edge.mp t.1).2⟩
  exact Reachable.trans (incl v (hi.mono (subcl small (self_mem_gcluster ..)))) (Reachable.symm hv)

private def Rich (G : SimpleGraph V) (w : Ω V) (W : Finset V) (k : ℕ) : Prop :=
  ∀ F : Finset V, F.card ≤ k → ∃ a ∈ W, (gcluster G w a).Infinite ∧
    ∀ v ∈ F, v ∉ gcluster G w a

private lemma richFinite {w : Ω V} (h : Escapes G w) (k : ℕ) : ∃ W, Rich G w W k := by
  classical
  suffices ∀ (n : ℕ) (T : Finset V), ∃ W : Finset V, ∀ F : Finset V, F.card ≤ n →
      ∃ a ∈ W, (gcluster G w a).Infinite ∧ ∀ v ∈ T ∪ F, v ∉ gcluster G w a by
    simpa [Rich] using this k ∅
  intro n
  induction n with
  | zero =>
    intro T
    obtain ⟨a, ha, avoid⟩ := h T
    refine ⟨{a}, fun F hf ↦ ⟨a, by simp, ha, ?_⟩⟩
    simpa [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)] using avoid
  | succ n ih =>
    intro T
    obtain ⟨a, ha, avoid⟩ := h T
    obtain ⟨W, hw⟩ := ih (insert a T)
    refine ⟨insert a W, fun F hf ↦ ?_⟩
    by_cases e : ∃ v ∈ F, v ∈ gcluster G w a
    · obtain ⟨v, hv, r⟩ := e
      obtain ⟨b, hb, ib, out⟩ := hw (F.erase v) (by
        rw [Finset.card_erase_of_mem hv]
        omega)
      refine ⟨b, Finset.mem_insert_of_mem hb, ib, fun y hy ry ↦ ?_⟩
      by_cases eq : y = v
      · subst y
        exact out a (by simp) (Reachable.trans ry (Reachable.symm r))
      exact out y (by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at *
                      tauto) ry
    push Not at e
    exact ⟨a, Finset.mem_insert_self .., ha, fun v hv ↦
      (Finset.mem_union.mp hv).elim (avoid _) (e _)⟩

private lemma richM [Countable V] (G : SimpleGraph V) (W : Finset V) (k : ℕ) :
    MeasurableSet {w | Rich G w W k} :=
  allM fun _ ↦ allM fun _ ↦ exM fun a ↦ bothM (.const _) <| bothM
    (infM G measurable_id a) (allM fun v ↦ allM fun _ ↦ (reachM G measurable_id a v).compl)

private lemma richWindow [Countable V] [DecidableEq V] {p : unitInterval}
    (he : ∀ᵐ w ∂law V p, Escapes G w) (k : ℕ) :
    ∃ W : Finset V, ∀ φ : G ≃g G, 1 / 2 ≤ law V p {w | Rich G w (W.image φ) k} := by
  classical
  let A (W : Finset V) := {w | Rich G w W k}
  have mon : Monotone A := by
    intro W U le w hw F hf
    obtain ⟨a, ha, h⟩ := hw F hf
    exact ⟨a, le ha, h⟩
  have full : law V p (⋃ W, A W) = 1 :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun W ↦ richM G W k)).mp
      (he.mono fun _ h ↦ mem_iUnion.mpr (richFinite h k))
  have lim := tendsto_measure_iUnion_atTop (μ := law V p) mon
  rw [full] at lim
  obtain ⟨W, hw⟩ := (lim.eventually (lt_mem_nhds
    (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))).exists
  refine ⟨W, fun φ ↦ ?_⟩
  change 1 / 2 < law V p (A W) at hw
  rw [← (shift φ p).measure_preimage (richM G W k).nullMeasurableSet] at hw
  apply hw.le.trans
  apply measure_mono
  intro w h F hf
  obtain ⟨a, ha, ia, da⟩ := h (F.image φ.symm) (Finset.card_image_le.trans hf)
  refine ⟨φ a, Finset.mem_image_of_mem _ ha, (shiftInf φ w a).mp ia, fun v hv hr ↦ ?_⟩
  exact da _ (Finset.mem_image_of_mem _ hv) ((shifted φ w a _).mpr (by simpa using hr))

private lemma price {I : Type} (m : I → Measure Bool) [∀ i, IsProbabilityMeasure (m i)]
    {A B : Set (I → Bool)} (ma : MeasurableSet A) (s : Finset I)
    (ra : Reads (s : Set I)ᶜ A) (success : ∀ w ∈ A, (∀ i ∈ s, w i = true) → w ∈ B) :
    Measure.infinitePi m A * (∏ i ∈ s, m i {true}) ≤ Measure.infinitePi m (A ∩ B) := by
  let U := (s : Set I).pi fun _ ↦ ({true} : Set Bool)
  have mu : MeasurableSet U := MeasurableSet.pi s.countable_toSet fun _ _ ↦
    measurableSet_singleton _
  have ru : Reads (s : Set I) U := fun _ _ hw e i hi ↦ by rw [← e hi]; exact hw i hi
  have eq := factor m mu ma ru ra
  rw [Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), mul_comm] at eq
  rw [← eq]
  exact measure_mono fun w hw ↦ ⟨hw.2, success w hw.2 hw.1⟩

private lemma patch (hc : G.Connected) (x : V) (F : Finset V) :
    ∃ (T : Finset V) (s : Finset (Sym2 V)), F ⊆ T ∧
      (∀ a b, s(a, b) ∈ s → a ∈ T) ∧
      ∀ w : Ω V, (∀ e ∈ s, w e = true) → ∀ y ∈ T, y ∈ gcluster G w x := by
  classical
  have one (v : V) : ∃ (T : Finset V) (s : Finset (Sym2 V)), v ∈ T ∧
      (∀ a b, s(a, b) ∈ s → a ∈ T) ∧
      ∀ w : Ω V, (∀ e ∈ s, w e = true) → ∀ y ∈ T, y ∈ gcluster G w x := by
    refine propagate (hc x v) (P := fun v ↦ ∃ (T : Finset V) (s : Finset (Sym2 V)),
      v ∈ T ∧ (∀ a b, s(a, b) ∈ s → a ∈ T) ∧
      ∀ w : Ω V, (∀ e ∈ s, w e = true) → ∀ y ∈ T, y ∈ gcluster G w x) ?_ ?_
    · exact ⟨{x}, ∅, by simp [self_mem_gcluster]⟩
    rintro u z ⟨T, s, hu, ins, conn⟩ e
    refine ⟨insert z T, insert s(u, z) s, by simp, ?_, ?_⟩
    · intro a b h
      rcases Finset.mem_insert.mp h with eq | old
      · have : a ∈ s(u, z) := eq ▸ Sym2.mem_mk_left a b
        rcases Sym2.mem_iff.mp this with rfl | rfl <;> simp [hu]
      exact Finset.mem_insert_of_mem (ins a b old)
    intro w hw y hy
    have base := conn w fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    rcases Finset.mem_insert.mp hy with rfl | old
    · exact Reachable.trans (base _ hu) (edge.mpr ⟨e, hw _ (Finset.mem_insert_self ..)⟩).reachable
    exact base _ old
  choose T s hit ins conn using one
  refine ⟨F.biUnion T, F.biUnion s, fun v hv ↦ Finset.mem_biUnion.mpr ⟨v, hv, hit v⟩,
    fun a b h ↦ ?_, fun w hw v hv ↦ ?_⟩
  · obtain ⟨y, hy, e⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨y, hy, ins y a b e⟩
  obtain ⟨y, hy, e⟩ := Finset.mem_biUnion.mp hv
  exact conn y w (fun i hi ↦ hw i (Finset.mem_biUnion.mpr ⟨y, hy, hi⟩)) v e

open scoped Classical in
private def mask (S : Set (Sym2 V)) (w : Ω V) : Ω V :=
  fun i ↦ if i ∈ S then false else w i

private lemma maskM (S : Set (Sym2 V)) : Measurable (mask S) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  by_cases h : e ∈ S <;> simp [mask, h, measurable_pi_apply]

private lemma firstHit {w : Ω V} {x : V} (K : Set V) (S : Set (Sym2 V))
    (inside : ∀ a b, s(a, b) ∈ S → a ∈ K)
    (hit : ∃ v ∈ K, v ∈ gcluster G w x) :
    ∃ v ∈ K, v ∈ gcluster G (mask S w) x := by
  classical
  by_contra! no
  obtain ⟨v, hv, hr⟩ := hit
  apply no v hv
  refine propagate (H := openSubgraph G w) (a := x) (b := v) hr
    (P := fun u ↦ u ∈ gcluster G (mask S w) x) (self_mem_gcluster ..) ?_
  intro a b ha e
  have out : s(a, b) ∉ S := fun h ↦ no a (inside a b h) ha
  exact Reachable.trans ha (edge.mpr ⟨(edge.mp e).1, by simp [mask, out, (edge.mp e).2]⟩).reachable

-- Every infinite cluster contains a translate of any specified finite window.
-- Mask all eligible connecting paths far from the cylinder and stop at their first vertex.
private lemma windows [Countable V] (hc : G.Connected)
    (hl : ∀ v, (G.neighborSet v).Finite) (ht : IsQuasiTransitive G)
    {p : unitInterval} (hp : coin p {true} ≠ 0) (x : V) (W : Finset V) :
    ∀ᵐ w ∂law V p, (gcluster G w x).Infinite →
      ∃ φ : G ≃g G, ∀ v ∈ W, φ v ∈ gcluster G w x := by
  classical
  obtain ⟨R, rep⟩ := ht
  obtain ⟨T, s, sub, ins, conn⟩ := patch hc x (W ∪ R)
  let B := {w : Ω V | (gcluster G w x).Infinite ∧
    ¬ ∃ φ : G ≃g G, ∀ v ∈ W, φ v ∈ gcluster G w x}
  have mb : MeasurableSet B := by
    let Q := {U : Finset V | ∃ φ : G ≃g G, W.image φ = U}
    have eq : B = {w | (gcluster G w x).Infinite ∧
        ¬ ∃ U ∈ Q, ∀ v ∈ U, v ∈ gcluster G w x} := by
      ext w
      simp only [B, Q, mem_ofPred_eq, exists_exists_eq_and, Finset.forall_mem_image]
    rw [eq]
    refine bothM (infM G measurable_id x) (MeasurableSet.compl (s :=
      {w | ∃ U ∈ Q, ∀ v ∈ U, v ∈ gcluster G w x}) ?_)
    exact exM fun _ ↦ bothM (.const _) (allM fun v ↦ allM fun _ ↦ reachM G measurable_id x v)
  suffices law V p B = 0 by simpa only [ae_iff, not_imp] using this
  by_contra h
  obtain ⟨F, D, md, rd, small⟩ := dense mb h (pos_of_ne_zero (pow_ne_zero s.card hp))
  let good (φ : G ≃g G) := ∀ a ∈ T, φ a ∉ endsOf F
  let K := {v | ∃ φ : G ≃g G, good φ ∧ ∃ a ∈ T, φ a = v}
  let S := {e | ∃ φ : G ≃g G, good φ ∧ e ∈ s.image (Sym2.map φ)}
  have source (a b : V) (φ : G ≃g G) (e : s(a, b) ∈ s.image (Sym2.map φ)) :
      φ.symm a ∈ T := by
    apply ins _ (φ.symm b)
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp e
    have := congrArg (Sym2.map φ.symm) eq
    have back : Sym2.map φ.symm (Sym2.map φ i) = i := by
      induction i using Sym2.inductionOn with
      | _ u v => simp
    rw [back] at this
    rw [this] at hi
    exact hi
  have inside (a b) (e : s(a, b) ∈ S) : a ∈ K := by
    obtain ⟨φ, hg, he⟩ := e
    exact ⟨φ, hg, _, source a b φ he, φ.apply_symm_apply a⟩
  have safe (i) (hi : i ∈ F) : i ∉ S := by
    induction i using Sym2.inductionOn with
    | _ a b =>
      intro e
      obtain ⟨φ, hg, u, hu, eq⟩ := inside a b e
      exact hg u hu (eq.symm ▸ endpoint hi)
  let A (v : V) := D ∩ {w | v ∈ K ∧ v ∈ gcluster G (mask S w) x}
  apply small.not_ge
  apply trials (md.diff mb) _ A (fun _ ↦ Sᶜ)
    (fun v ↦ md.inter (bothM (.const _) (reachM G (maskM S) x v)))
  · apply Eventually.of_forall
    rintro w ⟨hw, hi, _⟩
    have finite := T.finite_toSet.biUnion fun a _ ↦
      R.finite_toSet.biUnion fun b _ ↦ nearFinite hc hl (endsOf F) a b
    obtain ⟨y, hy, out⟩ := hi.exists_notMem_finite finite
    obtain ⟨φ, b, hb, eq⟩ := rep y
    have hg : good φ := fun a ha bad ↦ out (mem_biUnion ha (mem_biUnion hb ⟨φ, bad, eq⟩))
    obtain ⟨v, hv, hr⟩ := firstHit K S inside (G := G) (w := w) (x := x)
      ⟨y, ⟨φ, hg, b, sub (Finset.mem_union_right _ hb), eq⟩, hy⟩
    exact mem_iUnion.mpr ⟨v, hw, hv, hr⟩
  · intro _ w z _ e v
    have eq : mask S w = mask S z := by
      funext i
      by_cases hi : i ∈ S
      · simp [mask, hi]
      simp [mask, hi, e hi]
    simp only [A, mem_inter_iff, mem_ofPred_eq, eq, rd.iff (e.mono (fun i hi ↦ safe i hi))]
  intro v U ne mu su ru
  obtain ⟨w, hw⟩ := ne
  obtain ⟨φ, hg, u, hu, eq⟩ := (su hw).2.1
  have pr := price (fun _ ↦ coin p) (B := D \ B) mu (s.image (Sym2.map φ))
    (fun _ _ h' e ↦ ru h' (e.mono (show Sᶜ ⊆ (↑(s.image (Sym2.map φ)) :
      Set (Sym2 V))ᶜ from fun _ hi him ↦ hi ⟨φ, hg, him⟩)))
  simp only [Finset.prod_const, Finset.card_image_of_injective _ (Sym2.map.injective φ.injective)]
    at pr
  apply pr
  intro z hz hzopen
  refine ⟨(su hz).1, fun bad ↦ bad.2 ⟨φ, fun a ha ↦ ?_⟩⟩
  have le : openSubgraph G (mask S z) ≤ openSubgraph G z := by
    intro i j hij
    have t := (edge.mp hij).2
    simp [mask] at t
    exact edge.mpr ⟨(edge.mp hij).1, by tauto⟩
  have rv := Reachable.mono le (show (openSubgraph G (mask S z)).Reachable x v from
    (su hz).2.2)
  have path (b) (hb : b ∈ T) : φ b ∈ gcluster G z (φ x) :=
    (shifted φ z x b).mp (conn _ (fun i hi ↦ hzopen _ (Finset.mem_image_of_mem _ hi)) b hb)
  rw [← eq] at rv
  exact rv.trans ((Reachable.symm (path u hu)).trans (path a (sub (Finset.mem_union_left _ ha))))

private abbrev Label (V : Type) := Sym2 V × Bool

private abbrev Sample (V : Type) := Label V → Bool

private abbrev mix (V : Type) (q r : unitInterval) : Measure (Sample V) :=
  Measure.infinitePi fun i ↦ coin (if i.2 then r else q)

private def view (b : Bool) (w : Sample V) : Ω V :=
  fun e ↦ w (e, false) || (b && w (e, true))

private lemma viewM (b : Bool) : Measurable (view (V := V) b) := by
  apply measurable_pi_iff.mpr
  intro e
  have pair : Measurable (fun w : Sample V ↦ (w (e, false), w (e, true))) := by fun_prop
  exact (Measurable.of_discrete (f := fun z : Bool × Bool ↦ z.1 || (b && z.2))).comp pair

private lemma joinCoin (q r p : unitInterval)
    (hp : (1 - (q : ℝ)) * (1 - (r : ℝ)) = 1 - (p : ℝ)) :
    (Measure.infinitePi fun i : Bool ↦ coin (if i then r else q)).map
      (fun z ↦ z false || z true) = coin p := by
  let m := fun i : Bool ↦ coin (if i then r else q)
  let f := fun z : Bool → Bool ↦ z false || z true
  have mf : Measurable f := Measurable.of_discrete
  have eq : (Measure.infinitePi m).map f {false} = coin p {false} := by
    rw [Measure.map_apply mf (measurableSet_singleton _)]
    have e : f ⁻¹' {false} = Set.univ.pi (fun _ ↦ ({false} : Set Bool)) := by
      ext z
      simp [f]
    rw [e, Measure.infinitePi_eq_pi, Measure.pi_pi]
    simp only [m, coin, ite_true, Fintype.univ_bool, Finset.mem_singleton,
      Bool.true_eq_false, not_false_eq_true,
      Finset.prod_insert, Finset.prod_singleton, MeasurableSpace.measurableSet_top,
      mem_singleton_iff, bernoulliMeasure_apply_of_notMem_of_mem]
    rw [← ENNReal.coe_mul, ENNReal.coe_inj]
    apply Subtype.ext
    change (1 - (r : ℝ)) * (1 - (q : ℝ)) = 1 - (p : ℝ)
    exact (mul_comm ..).trans hp
  have : IsProbabilityMeasure ((Measure.infinitePi m).map f) :=
    ⟨by rw [Measure.map_apply mf .univ, preimage_univ, measure_univ]⟩
  change (Measure.infinitePi m).map f = _
  ext s
  have cases : s = ∅ ∨ s = {false} ∨ s = ({false} : Set Bool)ᶜ ∨ s = univ := by
    by_cases a : false ∈ s <;> by_cases b : true ∈ s <;>
      simp [Set.ext_iff, Bool.forall_bool, a, b]
  rcases cases with rfl | rfl | rfl | rfl
  · simp
  · exact eq
  · rw [prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _), eq]
  rw [measure_univ, measure_univ]

private lemma coupled (V : Type) (q r p : unitInterval)
    (hp : (1 - (q : ℝ)) * (1 - (r : ℝ)) = 1 - (p : ℝ)) (b : Bool) :
    MeasurePreserving (view b) (mix V q r) (law V (if b then p else q)) := by
  refine ⟨viewM b, ?_⟩
  let m := fun i : Bool ↦ coin (if i then r else q)
  let f := fun z : Bool → Bool ↦ z false || (b && z true)
  have mf : Measurable f := Measurable.of_discrete
  have eq : (Measure.infinitePi m).map f = coin (if b then p else q) := by
    cases b
    · simpa [f, m] using Measure.infinitePi_map_eval m false
    · exact joinCoin q r p hp
  let g := MeasurableEquiv.curry (Sym2 V) Bool Bool
  change (mix V q r).map ((fun w e ↦ f (w e)) ∘ g) = _
  have mg : Measurable (fun w : Sym2 V → Bool → Bool ↦ fun e ↦ f (w e)) :=
    measurable_pi_iff.mpr fun i ↦ mf.comp (measurable_pi_apply i)
  rw [← Measure.map_map mg g.measurable]
  have curry : (mix V q r).map g = Measure.infinitePi fun _ : Sym2 V ↦ Measure.infinitePi m :=
    Measure.infinitePi_map_curry fun _ ↦ m
  rw [curry, Measure.infinitePi_map_pi _ (fun _ ↦ mf)]
  simp only [eq, law]

private lemma view_le (b : Bool) (w : Sample V) :
    openSubgraph G (view b w) ≤ openSubgraph G (view true w) := by
  intro a d e
  obtain ⟨h, t⟩ := edge.mp e
  exact edge.mpr ⟨h, by cases b <;> simp_all [view]⟩

private lemma monoPercolates [Countable V] {q r p : unitInterval}
    (hp : (1 - (q : ℝ)) * (1 - (r : ℝ)) = 1 - (p : ℝ))
    (hq : law V q {w | Percolates G w} ≠ 0) :
    law V p {w | Percolates G w} ≠ 0 := by
  have ma : MeasurableSet {w | Percolates G w} := exM fun x ↦ infM G measurable_id x
  have lo : MeasurePreserving (view false) (mix V q r) (law V q) := coupled V q r p hp false
  have hi : MeasurePreserving (view true) (mix V q r) (law V p) := coupled V q r p hp true
  rw [← lo.measure_preimage ma.nullMeasurableSet] at hq
  rw [← hi.measure_preimage ma.nullMeasurableSet]
  refine fun e ↦ hq (measure_mono_null ?_ e)
  rintro w ⟨x, hx⟩
  exact ⟨x, hx.mono (subcl (view_le false w) (self_mem_gcluster ..))⟩

open scoped Classical in
private def boundary (G : SimpleGraph V) (hl : ∀ v, (G.neighborSet v).Finite) (K : Finset V) :=
  K.biUnion fun a ↦ (hl a).toFinset.image fun b ↦ s(a, b)

private lemma touches {hl : ∀ v, (G.neighborSet v).Finite} {K : Finset V} {u v : V}
    (e : G.Adj u v) (h : u ∈ K) : s(u, v) ∈ boundary G hl K := by
  classical
  exact Finset.mem_biUnion.mpr ⟨u, h, Finset.mem_image.mpr
    ⟨v, (hl u).mem_toFinset.mpr e, rfl⟩⟩

private def attaches (G : SimpleGraph V) (K : Finset V) (F : Finset (Sym2 V))
    (z : Ω V) (i : V × V) :=
  i.1 ∈ K ∧ G.Adj i.1 i.2 ∧ s(i.1, i.2) ∉ F ∧ (gcluster G z i.2).Infinite

private def pairAt (G : SimpleGraph V) (K : Finset V) (F : Finset (Sym2 V))
    (z : Ω V) (i : (V × V) × V × V) :=
  attaches G K F z i.1 ∧ attaches G K F z i.2 ∧ i.2.2 ∉ gcluster G z i.1.2

private lemma pairM [Countable V] {X : Type} [MeasurableSpace X] (G : SimpleGraph V)
    (K : Finset V) (F : Finset (Sym2 V)) {f : X → Ω V} (mf : Measurable f) (i) :
    MeasurableSet {w | pairAt G K F (f w) i} := by
  have h (j : V × V) : MeasurableSet {w | attaches G K F (f w) j} :=
    bothM (.const _) (bothM (.const _) (bothM (.const _) (infM G mf j.2)))
  exact bothM (h _) (bothM (h _) (reachM G mf _ _).compl)

open scoped Classical in
private def removed (G : SimpleGraph V) (hl : ∀ v, (G.neighborSet v).Finite)
    (K : Finset V) (F : Finset (Sym2 V)) := boundary G hl K ∪ F

-- Start with two different infinite clusters avoiding the prescribed edges.
-- After cutting all edges incident to the explored vertices, each cluster leaves an
-- infinite component attached by an edge eligible for opening.
private lemma richPair (hl : ∀ v, (G.neighborSet v).Finite) {w : Ω V}
    {K W : Finset V} {F : Finset (Sym2 V)} (sub : W ⊆ K)
    (h : Rich G w W ((endsOf F).card + 1)) :
    ∃ i, pairAt G K F (cut w (removed G hl K F)) i := by
  classical
  let s := removed G hl K F
  have one (a) (ha : a ∈ W) (ia : (gcluster G w a).Infinite)
      (out : ∀ v ∈ endsOf F, v ∉ gcluster G w a) :
      ∃ i, attaches G K F (cut w s) i ∧ i.2 ∈ gcluster G w a := by
    obtain ⟨v, hv, iv, e⟩ := afterCut ia s
    have vk : v ∉ K := by
      intro bad
      apply iv
      apply (Set.finite_singleton v).subset
      intro y hy
      refine propagate (H := openSubgraph G (cut w s)) (a := v) (b := y) hy
        (P := fun z ↦ z = v) rfl ?_
      rintro u z rfl adj
      exact False.elim ((cut_edge.mp adj).2
        (Finset.mem_union_left _ (touches (edge.mp (cut_edge.mp adj).1).1 bad)))
    rcases e with rfl | ⟨u, hu, adj⟩
    · exact (vk (sub ha)).elim
    have nf : s(u, v) ∉ F := fun he ↦ out v (endpoint (v := u) (Sym2.eq_swap ▸ he)) hv
    obtain ⟨b, hb, he⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hu).resolve_right nf)
    obtain ⟨c, _, eq⟩ := Finset.mem_image.mp he
    have bk : b = u ∨ b = v := Sym2.mem_iff.mp (eq ▸ Sym2.mem_mk_left b c)
    have bu := bk.resolve_right (fun e ↦ vk (e ▸ hb))
    exact ⟨(u, v), ⟨bu ▸ hb, (edge.mp adj).1, nf, iv⟩, hv⟩
  obtain ⟨a, ha, ia, da⟩ := h (endsOf F) (Nat.le_succ _)
  obtain ⟨b, hb, ib, db⟩ := h (insert a (endsOf F)) (Finset.card_insert_le ..)
  obtain ⟨i, hi, ri⟩ := one a ha ia da
  obtain ⟨j, hj, rj⟩ := one b hb ib (fun _ hv ↦ db _ (Finset.mem_insert_of_mem hv))
  exact ⟨(i, j), hi, hj, fun hr ↦ db a (Finset.mem_insert_self ..)
    (Reachable.trans rj (Reachable.symm (Reachable.trans ri (Reachable.mono (cut_le G w s) hr))))⟩

private def limited (s : Finset (Sym2 V)) (w : Ω V) := mask (↑s : Set (Sym2 V))ᶜ w

private lemma limited_edge {w : Ω V} {s : Finset (Sym2 V)} {a b : V} :
    (openSubgraph G (limited s w)).Adj a b ↔
      (openSubgraph G w).Adj a b ∧ s(a, b) ∈ s := by
  classical
  by_cases h : s(a, b) ∈ s <;> simp [edge, limited, mask, h]

private lemma limitedFinite (G : SimpleGraph V) (x : V) (s : Finset (Sym2 V)) (w : Ω V) :
    (gcluster G (limited s w) x).Finite := by
  apply ((endsOf s).finite_toSet.insert x).subset
  intro y hy
  refine propagate (H := openSubgraph G (limited s w)) (a := x) (b := y) hy
    (P := fun u ↦ u ∈ insert x (↑(endsOf s) : Set V)) (Or.inl rfl) ?_
  exact fun a b _ e ↦ Or.inr (endpoint (v := a) (limited_edge.mp e.symm).2)

private def seen (G : SimpleGraph V) (hl : ∀ v, (G.neighborSet v).Finite) (b : Bool)
    (F : Finset (Label V)) (K : Finset V) : Set (Label V) :=
  {i | i ∈ F ∨ (i.1 ∈ boundary G hl K ∧ (i.2 = false ∨ b = true))}

private lemma sameCluster (hl : ∀ v, (G.neighborSet v).Finite) {b : Bool}
    {F : Finset (Label V)} {K : Finset V} {x : V} {w z : Sample V} {s : Finset (Sym2 V)}
    (hk : gcluster G (limited s (view b w)) x = ↑K) (he : EqOn w z (seen G hl b F K)) :
    gcluster G (limited s (view b z)) x = ↑K := by
  have eq (a d) (ha : a ∈ (K : Set V)) (e : G.Adj a d) :
      (openSubgraph G (limited s (view b w))).Adj a d ↔
      (openSubgraph G (limited s (view b z))).Adj a d := by
    have h := touches (hl := hl) e ha
    have h₁ := he (show (s(a, d), false) ∈ seen G hl b F K from Or.inr ⟨h, Or.inl rfl⟩)
    rw [limited_edge, limited_edge, edge, edge]
    by_cases hb : b = true
    · have h₂ := he (show (s(a, d), true) ∈ seen G hl b F K from Or.inr ⟨h, Or.inr hb⟩)
      simp only [view, h₁, h₂]
    simp [view, h₁, hb]
  rw [← hk]
  ext y
  constructor
  · intro hy
    refine propagate (H := openSubgraph G (limited s (view b z))) (a := x) (b := y) hy
      (P := fun u ↦ u ∈ gcluster G (limited s (view b w)) x) (self_mem_gcluster ..) ?_
    intro a d ha e
    exact Reachable.trans ha ((eq a d (hk ▸ ha)
      (edge.mp (limited_edge.mp e).1).1).mpr e).reachable
  intro hy
  have t : y ∈ gcluster G (limited s (view b w)) x ∧
      y ∈ gcluster G (limited s (view b z)) x := by
    refine propagate (H := openSubgraph G (limited s (view b w))) (a := x) (b := y) hy
      (P := fun u ↦ u ∈ gcluster G (limited s (view b w)) x ∧
        u ∈ gcluster G (limited s (view b z)) x) ⟨self_mem_gcluster .., self_mem_gcluster ..⟩ ?_
    intro a d ha e
    exact ⟨Reachable.trans ha.1 e.reachable, Reachable.trans ha.2
      ((eq a d (hk ▸ ha.1) (edge.mp (limited_edge.mp e).1).1).mp e).reachable⟩
  exact t.2

private lemma cut_agree {w z : Sample V} {s : Finset (Sym2 V)} (b : Bool)
    (h : ∀ i : Label V, i.1 ∉ s → w i = z i) :
    cut (view b w) s = cut (view b z) s := by
  classical
  funext i
  by_cases hi : i ∈ s
  · simp [cut, hi]
  simp only [cut, view, h (i, false) hi, h (i, true) hi]

-- Restrict the exploration to a finite set of edges and group outcomes by the
-- resulting cluster K. Once K contains a translated window, the independent exterior
-- has probability at least one half of providing a pair of attachments. The parameter
-- c bounds the conditional probability of turning that pair into the desired event.
open scoped Classical in
private lemma explore [Countable V]
    (hl : ∀ v, (G.neighborSet v).Finite) (x : V) (b : Bool)
    {q r : unitInterval} {F : Finset (Label V)} {D Y : Set (Sample V)}
    (md : MeasurableSet D) (rd : Reads F D) (my : MeasurableSet Y)
    (win : ∀ W : Finset V, ∀ᵐ w ∂mix V q r, (gcluster G (view b w) x).Infinite →
      ∃ φ : G ≃g G, ∀ v ∈ W, φ v ∈ gcluster G (view b w) x)
    {l : unitInterval} (mp : MeasurePreserving (view (!b)) (mix V q r) (law V l))
    (he : ∀ᵐ z ∂law V l, Escapes G z) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (cost : ∀ K U, MeasurableSet U → Reads (seen G hl b F K) U → U ⊆ D →
      (∀ w ∈ U, ∀ a ∈ K, a ∈ gcluster G (view b w) x) →
      mix V q r (U ∩ {w | ∃ i, pairAt G K (F.image Prod.fst)
        (cut (view (!b) w) (removed G hl K (F.image Prod.fst))) i}) * c ≤ mix V q r (U ∩ Y)) :
    mix V q r (D ∩ {w | (gcluster G (view b w) x).Infinite}) * (1 / 2 * c) ≤
      mix V q r Y := by
  classical
  let T := F.image Prod.fst
  let μ := mix V q r
  let k := (endsOf T).card + 1
  obtain ⟨W, hw⟩ := richWindow he k
  let C (s) (w : Sample V) := gcluster G (limited s (view b w)) x
  let fits (A : Set V) := ∃ φ : G ≃g G, ∀ v ∈ W, φ v ∈ A
  let B (s) := D ∩ {w | fits (C s w)}
  have mon : Monotone B := by
    rintro s t le w ⟨hd, φ, hφ⟩
    refine ⟨hd, φ, fun v hv ↦ Reachable.mono ?_ (hφ v hv)⟩
    intro a d e
    exact limited_edge.mpr ⟨(limited_edge.mp e).1, le (limited_edge.mp e).2⟩
  have sub : D ∩ {w | (gcluster G (view b w) x).Infinite} ≤ᵐ[μ] ⋃ s, B s := by
    filter_upwards [win W] with w h hw'
    obtain ⟨φ, hφ⟩ := h hw'.2
    choose! s hs using fun v hv ↦ witness (hφ v hv)
    refine mem_iUnion.mpr ⟨W.biUnion s, hw'.1, φ, fun v hv ↦ hs v hv _ ?_⟩
    intro i hi yes
    have hi' : i ∈ W.biUnion s := Finset.mem_biUnion.mpr ⟨v, hv, hi⟩
    simp only [limited, mask, mem_compl_iff, Finset.mem_coe, hi', not_true_eq_false,
      ite_false, yes]
  apply (mul_le_mul_left (measure_mono_ae sub) _).trans
  apply le_of_tendsto' (ENNReal.Tendsto.mul_const (tendsto_measure_iUnion_atTop (μ := μ) mon)
    (Or.inr (ENNReal.mul_ne_top (by finiteness) hc)))
  intro s
  let A (K : Finset V) := D ∩ {w | C s w = ↑K ∧ fits K}
  have ma (K) : MeasurableSet (A K) := by
    apply md.inter
    refine bothM ?_ (.const _)
    simp_rw [Set.ext_iff]
    apply allM
    intro v
    have m := reachM G ((maskM (↑s : Set (Sym2 V))ᶜ).comp (viewM b)) x v
    by_cases hv : v ∈ K
    · simpa [hv, C, limited] using m
    simp only [Finset.mem_coe, hv, iff_false]
    exact m.compl
  apply trials my _ A (seen G hl b F) ma
  · apply Eventually.of_forall
    rintro w ⟨hd, fit⟩
    have fin := limitedFinite G x s (view b w)
    refine mem_iUnion.mpr ⟨fin.toFinset, hd, fin.coe_toFinset.symm, ?_⟩
    rwa [fin.coe_toFinset]
  · intro K w z h e J
    have eq : C s z = ↑K := sameCluster hl h.2.1 e
    have de := rd.iff (e.mono (show (↑F : Set (Label V)) ⊆ seen G hl b F K from
      fun _ hi ↦ Or.inl hi))
    simp only [A, mem_inter_iff, mem_ofPred_eq, de, eq, h.2.1]
  intro K U ne mu su ru
  let R := removed G hl K T
  let E := {w : Sample V | ∃ i, pairAt G K T (cut (view (!b) w) R) i}
  have me : MeasurableSet E := exM fun i ↦ pairM G K T ((cutM R).comp (viewM _)) i
  have re : Reads (seen G hl b F K)ᶜ E := by
    intro w z h eq
    have e : cut (view (!b) w) R = cut (view (!b) z) R := by
      apply cut_agree
      intro i hi
      apply eq
      rintro (hf | hb)
      · exact hi (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
      exact hi (Finset.mem_union_left _ hb.1)
    simpa only [E, mem_ofPred_eq, ← e] using! h
  obtain ⟨w, h⟩ := ne
  obtain ⟨φ, fit⟩ := (su h).2.2
  have le : 1 / 2 ≤ μ E := by
    have low := hw φ
    rw [← mp.measure_preimage (richM G _ _).nullMeasurableSet] at low
    apply low.trans
    apply measure_mono
    intro z hz
    exact richPair hl (Finset.image_subset_iff.mpr fit) hz
  rw [← mul_assoc]
  refine (mul_le_mul_left (mul_le_mul_right le (μ U)) c).trans ?_
  rw [← factor (fun i : Label V ↦ coin (if i.2 then r else q)) mu me ru re]
  refine cost K U mu ru (fun _ hu ↦ (su hu).1) ?_
  intro z hz a ha
  have ha' : a ∈ C s z := by rw [(su hz).2.1]; exact ha
  exact Reachable.mono (fun _ _ e ↦ (limited_edge.mp e).1) ha'

private def containsLow (G : SimpleGraph V) (x : V) (w : Sample V) :=
  ∃ v ∈ gcluster G (view true w) x, (gcluster G (view false w) v).Infinite

private def blocked (G : SimpleGraph V) (w : Sample V) (e : Sym2 V) :=
  ∃ v ∈ e, (gcluster G (view false w) v).Infinite

private def stopped (G : SimpleGraph V) (w : Sample V) : Ω V :=
  mask {e | blocked G w e} (view true w)

private lemma stoppedM [Countable V] (G : SimpleGraph V) : Measurable (stopped G) := by
  classical
  apply measurable_pi_iff.mpr
  intro e
  have mb : MeasurableSet {w | blocked G w e} :=
    exM fun v ↦ bothM (.const _) (infM G (viewM false) v)
  exact Measurable.ite mb measurable_const ((measurable_pi_apply e).comp (viewM true))

private lemma stopReach {x u : V} {w : Sample V} (h : u ∈ gcluster G (view true w) x)
    (no : ¬ containsLow G x w) : u ∈ gcluster G (stopped G w) x := by
  classical
  refine propagate (H := openSubgraph G (view true w)) (a := x) (b := u) h
    (P := fun v ↦ v ∈ gcluster G (stopped G w) x) (self_mem_gcluster ..) ?_
  intro a b ha e
  have le : openSubgraph G (stopped G w) ≤ openSubgraph G (view true w) := by
    intro y z hy
    have t := (edge.mp hy).2
    simp [stopped, mask] at t
    exact edge.mpr ⟨(edge.mp hy).1, by tauto⟩
  have r := Reachable.mono le (show (openSubgraph G (stopped G w)).Reachable x a from ha)
  have nb : ¬ blocked G w s(a, b) := by
    rintro ⟨v, hv, hi⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact no ⟨_, r, hi⟩
    exact no ⟨_, r.trans e.reachable, hi⟩
  exact Reachable.trans ha (edge.mpr ⟨(edge.mp e).1, by
    simp [stopped, mask, nb, (edge.mp e).2]⟩).reachable

-- Explore at the higher density. Stop before entering an infinite lower-density
-- cluster so that the extra coin on the entering edge remains independent.
private lemma acquire [Countable V] (hl : ∀ v, (G.neighborSet v).Finite) (x : V)
    {q r : unitInterval} (hr : coin r {true} ≠ 0)
    (win : ∀ W : Finset V, ∀ᵐ w ∂mix V q r, (gcluster G (view true w) x).Infinite →
      ∃ φ : G ≃g G, ∀ v ∈ W, φ v ∈ gcluster G (view true w) x)
    (mp : MeasurePreserving (view false) (mix V q r) (law V q))
    (he : ∀ᵐ z ∂law V q, Escapes G z) :
    ∀ᵐ w ∂mix V q r, (gcluster G (view true w) x).Infinite → containsLow G x w := by
  classical
  let B := {w | (gcluster G (view true w) x).Infinite ∧ ¬ containsLow G x w}
  have mb : MeasurableSet B := bothM (infM G (viewM true) x)
    (MeasurableSet.compl (s := {w | containsLow G x w}) (exM fun v ↦
      bothM (reachM G (viewM true) x v) (infM G (viewM false) v)))
  suffices mix V q r B = 0 by simpa only [ae_iff, not_imp] using this
  by_contra h
  let μ := mix V q r
  let c := coin r {true}
  obtain ⟨F, D, md, rd, small⟩ := dense mb h
    (ENNReal.mul_pos (ENNReal.half_pos one_ne_zero).ne' hr)
  let T := F.image Prod.fst
  let A (i : V × V) := D ∩ {w | G.Adj i.1 i.2 ∧ s(i.1, i.2) ∉ T ∧
    (gcluster G (view false w) i.2).Infinite ∧ i.1 ∈ gcluster G (stopped G w) x}
  have ma (i) : MeasurableSet (A i) := md.inter (bothM (.const _) (bothM (.const _)
    (bothM (infM G (viewM false) _) (reachM G (stoppedM G) _ _))))
  let Y := (D \ B) ∪ ⋃ i, A i
  have my : MeasurableSet Y := (md.diff mb).union (MeasurableSet.iUnion ma)
  have low : μ (D ∩ B) * (1 / 2) ≤ μ Y := by
    refine (mul_le_mul_left (measure_mono (show D ∩ B ⊆
      D ∩ {w | (gcluster G (view true w) x).Infinite} from fun _ h ↦ ⟨h.1, h.2.1⟩)) _).trans ?_
    rw [← mul_one (1 / 2 : ℝ≥0∞)]
    refine explore hl x true md rd my win mp he 1 ENNReal.one_ne_top ?_
    intro K U _ _ su conn
    rw [mul_one]
    apply measure_mono
    rintro w ⟨hu, i, ha, _⟩
    refine ⟨hu, ?_⟩
    by_cases hw : w ∈ B
    · exact Or.inr (mem_iUnion.mpr ⟨i.1, su hu, ha.2.1, ha.2.2.1,
        ha.2.2.2.mono (subcl (cut_le G _ _) (self_mem_gcluster ..)),
        stopReach (conn w hu _ ha.1) hw.2⟩)
    exact Or.inl ⟨su hu, hw⟩
  let key (i : V × V) : Label V := (s(i.1, i.2), true)
  let S (i : Option (V × V)) : Set (Label V) := i.elim univ fun j ↦ {key j}ᶜ
  apply small.not_ge
  rw [← mul_assoc]
  apply (mul_le_mul_left low c).trans
  -- Give priority to a reachable edge leading to an infinite lower-density cluster.
  let L := ⋃ i, A i
  let Z (i : Option (V × V)) := i.elim (Y \ L) A
  have ml : MeasurableSet L := MeasurableSet.iUnion ma
  have mz : ∀ i, MeasurableSet (Z i)
    | none => my.diff ml
    | some i => ma i
  refine trials (md.diff mb) c Z S mz ?_ ?_ ?_
  · apply Eventually.of_forall
    intro w hw
    by_cases e : w ∈ L
    · obtain ⟨i, hi⟩ := mem_iUnion.mp e
      exact mem_iUnion.mpr ⟨some i, hi⟩
    exact mem_iUnion.mpr ⟨none, hw, e⟩
  · rintro (_ | i) w z hw eq j
    · have e : w = z := funext fun _ ↦ eq (mem_univ _)
      rw [e]
    change w ∈ A i at hw
    have lo : view false w = view false z := by
      ext a
      simp [view, eq (show (a, false) ∈ S (some i) by simp [S, key])]
    have st : stopped G w = stopped G z := by
      funext a
      have bl : {e | blocked G w e} = {e | blocked G z e} := by simp only [blocked, lo]
      by_cases k : a = s(i.1, i.2)
      · have bb : a ∈ {e | blocked G w e} := ⟨i.2, k ▸ Sym2.mem_mk_right _ _, hw.2.2.2.1⟩
        simp [stopped, mask, ← bl, bb]
      have k₁ := eq (show (a, false) ∈ S (some i) by simp [S, key])
      have k₂ := eq (show (a, true) ∈ S (some i) by simp [S, key, k])
      simp only [stopped, mask, bl, view, k₁, k₂]
    have de := rd.iff (eq.mono (show (↑F : Set (Label V)) ⊆ S (some i) from by
      intro a ha bad
      change a = key i at bad
      subst a
      exact hw.2.2.1 (Finset.mem_image_of_mem Prod.fst ha)))
    have same (j) : w ∈ A j ↔ z ∈ A j := by
      simp only [A, mem_inter_iff, mem_ofPred_eq, de, lo, st]
    cases j with
    | some j => exact same j
    | none =>
      have hw' : w ∈ L := mem_iUnion.mpr ⟨i, hw⟩
      have hz' : z ∈ L := mem_iUnion.mpr ⟨i, (same i).mp hw⟩
      exact iff_of_false (fun h ↦ h.2 hw') (fun h ↦ h.2 hz')
  rintro (_ | i) U _ mu su ru
  · have sub : U ⊆ D \ B := fun _ h ↦ (su h).1.resolve_right (su h).2
    rw [inter_eq_self_of_subset_left sub]
    exact mul_le_of_le_one_right' prob_le_one
  have pr := price (fun i : Label V ↦ coin (if i.2 then r else q))
    (B := D \ B) mu {key i} (by simpa [S] using ru)
  simp only [Finset.prod_singleton, key, ite_true] at pr
  apply pr
  intro w hu op
  have h : w ∈ A i := su hu
  refine ⟨h.1, fun bad ↦ bad.2 ⟨i.2, ?_, h.2.2.2.1⟩⟩
  have le : openSubgraph G (stopped G w) ≤ openSubgraph G (view true w) := by
    intro y z hy
    have t := (edge.mp hy).2
    simp [stopped, mask] at t
    exact edge.mpr ⟨(edge.mp hy).1, by tauto⟩
  have yes : w (s(i.1, i.2), true) = true := op _ (Finset.mem_singleton_self _)
  exact Reachable.trans (Reachable.mono le h.2.2.2.2)
    (edge.mpr ⟨h.2.1, by simp [view, yes]⟩).reachable

-- Explore at the lower density. The extra coins on the two attachment edges
-- are still fresh. Opening both joins the two exterior components to the root.
private lemma divide [Countable V] (hl : ∀ v, (G.neighborSet v).Finite) (x : V)
    {q r p : unitInterval} (hr : coin r {true} ≠ 0)
    (win : ∀ W : Finset V, ∀ᵐ w ∂mix V q r, (gcluster G (view false w) x).Infinite →
      ∃ φ : G ≃g G, ∀ v ∈ W, φ v ∈ gcluster G (view false w) x)
    (mp : MeasurePreserving (view true) (mix V q r) (law V p))
    (he : ∀ᵐ z ∂law V p, Escapes G z) :
    ∀ᵐ w ∂mix V q r, (gcluster G (view false w) x).Infinite → Splits G (view true w) x := by
  classical
  let B := {w | (gcluster G (view false w) x).Infinite ∧ ¬ Splits G (view true w) x}
  have mb : MeasurableSet B := bothM (infM G (viewM false) x) (splitM G (viewM true) x).compl
  suffices mix V q r B = 0 by simpa only [ae_iff, not_imp] using this
  by_contra h
  let c := coin r {true}
  obtain ⟨F, D, md, rd, small⟩ := dense mb h
    (ENNReal.mul_pos (ENNReal.half_pos one_ne_zero).ne' (pow_ne_zero 2 hr))
  apply small.not_ge
  refine (mul_le_mul_left (measure_mono (show D ∩ B ⊆
    D ∩ {w | (gcluster G (view false w) x).Infinite} from fun _ h ↦ ⟨h.1, h.2.1⟩)) _).trans ?_
  refine explore hl x false md rd (md.diff mb) win mp he (c ^ 2)
    (ENNReal.pow_ne_top (measure_ne_top _ _)) ?_
  intro K U mu ru su conn
  let T := F.image Prod.fst
  let R := removed G hl K T
  let P (w : Sample V) := pairAt G K T (cut (view true w) R)
  let A (i) := U ∩ {w | P w i}
  let key (j : V × V) : Label V := (s(j.1, j.2), true)
  let keys (i : (V × V) × V × V) : Finset (Label V) := {key i.1, key i.2}
  let S (i) := (↑(keys i) : Set (Label V))ᶜ
  refine trials (mu.inter (md.diff mb)) (c ^ 2) A S
    (fun i ↦ mu.inter (pairM G K T ((cutM R).comp (viewM true)) i)) ?_ ?_ ?_
  · apply Eventually.of_forall
    rintro w ⟨hu, i, hi⟩
    exact mem_iUnion.mpr ⟨i, hu, hi⟩
  · intro i w z hw eq j
    have good (a : V × V) (ha : attaches G K T (cut (view true w) R) a) :
        key a ∉ seen G hl false F K ∧ (key a).1 ∈ R := by
      refine ⟨?_, Finset.mem_union_left _ (touches ha.2.1 ha.1)⟩
      rintro (hf | hb)
      · exact ha.2.2.1 (Finset.mem_image_of_mem Prod.fst hf)
      simp [key] at hb
    have both (a) (ha : a ∈ keys i) : a ∉ seen G hl false F K ∧ a.1 ∈ R := by
      simp only [keys, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact good _ hw.2.1
      exact good _ hw.2.2.1
    have e := cut_agree (s := R) true (w := w) (z := z)
      (fun a ha ↦ eq (fun hi ↦ ha (both a hi).2))
    have de := ru.iff (eq.mono (show seen G hl false F K ⊆ S i from
      fun a ha hi ↦ (both a hi).1 ha))
    simp only [A, P, mem_inter_iff, mem_ofPred_eq, de, e]
  intro i L ne ml sl rl
  have pr := price (fun i : Label V ↦ coin (if i.2 then r else q))
    (B := U ∩ (D \ B)) ml (keys i) rl
  have bound : c ^ 2 ≤ ∏ j ∈ keys i, coin (if j.2 then r else q) {true} := by
    by_cases e : key i.1 = key i.2
    · rw [show keys i = {key i.2} by simp [keys, e], Finset.prod_singleton, pow_two]
      exact mul_le_of_le_one_right' prob_le_one
    unfold keys
    rw [Finset.prod_insert (by simpa using e), Finset.prod_singleton, pow_two]
    exact le_rfl
  apply (mul_le_mul_right bound _).trans
  apply pr
  intro w hw op
  obtain ⟨hu, ha, hb, sep⟩ := sl hw
  have path (a : V × V) (h : attaches G K T (cut (view true w) R) a) (mem : key a ∈ keys i) :
      a.2 ∈ gcluster G (view true w) x := by
    have yes : w (s(a.1, a.2), true) = true := op _ mem
    exact Reachable.trans (Reachable.mono (view_le false w) (conn w hu _ h.1))
      (edge.mpr ⟨h.2.1, by simp [view, yes]⟩).reachable
  exact ⟨hu, su hu, fun bad ↦ bad.2 ⟨R, i.1.2, i.2.2, path _ ha (by simp [keys]),
    path _ hb (by simp [keys]), ha.2.2.2, hb.2.2.2, sep⟩⟩

private lemma extraCoin {q p : unitInterval} (h : (q : ℝ) < p) :
    ∃ r : unitInterval, 0 < (r : ℝ) ∧ (1 - (q : ℝ)) * (1 - (r : ℝ)) = 1 - (p : ℝ) := by
  have den : 0 < 1 - (q : ℝ) := sub_pos.mpr (h.trans_le p.property.2)
  have pos := div_pos (sub_pos.mpr h) den
  refine ⟨⟨((p : ℝ) - q) / (1 - q), pos.le, (div_le_one den).mpr
    (sub_le_sub_right p.property.2 (q : ℝ))⟩, pos, ?_⟩
  change (1 - (q : ℝ)) * (1 - ((p : ℝ) - q) / (1 - q)) = 1 - (p : ℝ)
  rw [mul_sub, mul_one, mul_div_cancel₀ _ den.ne']
  ring

private lemma positiveCoin {p : unitInterval} (h : 0 < (p : ℝ)) : coin p {true} ≠ 0 := by
  rw [coin_yes, ENNReal.coe_ne_zero]
  exact ne_of_gt (show 0 < unitInterval.toNNReal p from h)

private lemma noUnique {p : unitInterval} (hu : (p : ℝ) < bondUniquenessThreshold G) :
    law V p {w | UniqueInfiniteCluster G w} ≠ 1 := by
  intro h
  apply hu.not_ge
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro y (rfl | ⟨hy, _⟩)
    · exact zero_le_one
    exact hy
  exact Or.inr ⟨p.property.1, p.property.2, h⟩

private lemma lowerDensity [Countable V] {p : unitInterval} (hc : criticalProb G < p) :
    ∃ q : unitInterval, 0 < (q : ℝ) ∧ (q : ℝ) < p ∧
      law V q {w | Percolates G w} ≠ 0 := by
  obtain ⟨y, hy, lt⟩ := exists_lt_of_csInf_lt (show
    (insert 1 {y : ℝ | ∃ h0 : 0 ≤ y, ∃ h1 : y ≤ 1,
      0 < gbernoulliLaw (V := V) y h0 h1 {w | Percolates G w}} : Set ℝ).Nonempty from
    ⟨1, Or.inl rfl⟩) hc
  rcases hy with rfl | ⟨h0, h1, pos⟩
  · exact (lt.not_ge p.property.2).elim
  obtain ⟨z, yz, zp⟩ := exists_between lt
  let q : unitInterval := ⟨z, h0.trans yz.le, zp.le.trans p.property.2⟩
  let a : unitInterval := ⟨y, h0, h1⟩
  obtain ⟨r, _, eq⟩ := extraCoin (q := a) (p := q) yz
  exact ⟨q, h0.trans_lt yz, zp, monoPercolates (G := G) eq pos.ne'⟩

private lemma splitNull [Countable V] [Infinite V] (hc : G.Connected)
    (hl : ∀ v, (G.neighborSet v).Finite) (ht : IsQuasiTransitive G)
    {p : unitInterval} (hp : criticalProb G < p) (hu : (p : ℝ) < bondUniquenessThreshold G)
    (x : V) : law V p {w | (gcluster G w x).Infinite ∧ ¬ Splits G w x} = 0 := by
  obtain ⟨q, hq, lt, perc⟩ := lowerDensity hp
  obtain ⟨r, hr, eq⟩ := extraCoin lt
  have lo : MeasurePreserving (view false) (mix V q r) (law V q) := coupled V q r p eq false
  have hi : MeasurePreserving (view true) (mix V q r) (law V p) := coupled V q r p eq true
  have cq := positiveCoin hq
  have cp := positiveCoin (p := p) (hq.trans lt)
  have eq' := escapes hc hl ht q cq perc (noUnique (lt.trans hu))
  have ep := escapes hc hl ht p cp (monoPercolates eq perc) (noUnique hu)
  have h₁ := acquire hl x (positiveCoin hr)
    (fun W ↦ hi.quasiMeasurePreserving.ae (windows hc hl ht cp x W)) lo eq'
  have h₂ := ae_all_iff.mpr fun y ↦ divide hl y (positiveCoin hr)
    (fun W ↦ lo.quasiMeasurePreserving.ae (windows hc hl ht cq y W)) hi ep
  have m : MeasurableSet {w | (gcluster G w x).Infinite ∧ ¬ Splits G w x} :=
    bothM (infM G measurable_id x) (splitM G measurable_id x).compl
  rw [← hi.measure_preimage m.nullMeasurableSet]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h₁, h₂] with w h k bad
  obtain ⟨y, hy, iy⟩ := h bad.1
  obtain ⟨s, a, b, ha, hb, z⟩ := k y iy
  exact bad.2 ⟨s, a, b, Reachable.trans hy ha, Reachable.trans hy hb, z⟩

end

/--
Resolved true for p_c < p < p_u: Häggström, Peres and Schonmann prove that for Bernoulli bond
percolation on an infinite, locally finite, connected, quasi-transitive graph, almost surely, for
all p ∈ (p_c, p_u), every infinite cluster has precisely 2^ℵ₀ ends (Theorem 1.6), and present this
as confirming Benjamini–Schramm's Conjecture 5 except for the case p = p_c. Source: I. Benjamini and
O. Schramm, Percolation beyond ℤ^d, many questions and a few answers, Electron. Comm. Probab. 1
(1996), 71-82, Conjecture 5; resolution: O. Häggström, Y. Peres and R. H. Schonmann, Percolation on
transitive graphs as a coalescent process: relentless merging followed by simultaneous uniqueness,
in Perplexing Problems in Probability (Festschrift for H. Kesten), Progr. Probab. 44, Birkhäuser
(1999), 69-90, Theorem 1.6: 'Let G be an infinite, locally finite, connected, quasi-transitive
graph. Then, Ψ_G-a.s., for all p ∈ (p_c, p_u) every infinite p-cluster has precisely 2^ℵ₀ many
ends'; the paper adds that the proof extends to p = p_u when there are several infinite clusters
there, so that 'this theorem confirms Conjecture 5 of Benjamini and Schramm (except for the case p =
p_c, if infinitely many infinite clusters can exist there)'; see also R. Lyons and Y. Peres,
Probability on Trees and Networks (Cambridge, 2016), Theorem 8.32 and the notes to Chapter 8,
https://www.math.ucla.edu/~rhs/papers/hps.pdf.
-/
public theorem nonuniquenessClusterEnds_holds : nonuniquenessClusterEnds
    := by
  classical
  intro V inst G hV hc hl ht p hp0 hp1 hp hu
  let d : unitInterval := ⟨p, hp0, hp1⟩
  have lt : p < 1 := by
    apply lt_of_lt_of_le hu
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro y (rfl | ⟨hy, _⟩)
      · exact zero_le_one
      exact hy
    exact Or.inl rfl
  have close : coin d {false} ≠ 0 := by
    simp only [coin, MeasurableSpace.measurableSet_top, mem_singleton_iff, Bool.true_eq_false,
      not_false_eq_true, bernoulliMeasure_apply_of_notMem_of_mem, ENNReal.coe_ne_zero]
    exact ne_of_gt (show 0 < unitInterval.toNNReal (unitInterval.symm d) from sub_pos.mpr lt)
  have allCuts : ∀ᵐ w ∂law V d, ∀ s : Finset (Sym2 V), ∀ y,
      (gcluster G (cut w s) y).Infinite → Splits G (cut w s) y := by
    refine ae_all_iff.mpr fun s ↦ ae_all_iff.mpr fun y ↦ ?_
    have bad : MeasurableSet {w | (gcluster G w y).Infinite ∧ ¬ Splits G w y} :=
      bothM (infM G measurable_id y) (splitM G measurable_id y).compl
    filter_upwards [renew d s false close bad (splitNull hc hl ht hp hu y)] with w hw hi
    exact Classical.byContradiction fun h ↦ hw ⟨hi, h⟩
  filter_upwards [allCuts] with w hw x hx
  exact le_antisymm (ends_upper ((openSubgraph G w).induce (gcluster G w x)))
    (ends_lower G w x hx hw)

end MathlibExt.Probability.NonuniquenessClusterEndsAMR99Problem0085Wanted
