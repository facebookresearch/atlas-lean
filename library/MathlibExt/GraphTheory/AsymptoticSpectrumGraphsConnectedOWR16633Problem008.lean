/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Connectedness of the asymptotic spectrum of graphs

We prove that the asymptotic spectrum of finite graphs is connected in the topology of pointwise
convergence. The proof uses interpolation on coordinate-permutation classes in strong powers.

Reference: P. Vrana, *Probabilistic refinement of the asymptotic spectrum of graphs*,
Combinatorica 41 (2021), arXiv:1903.01857.


## Attribution
ulamai/UnsolvedMath (record UM-30003991, OWR-16633-008)
v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.AsymptoticSpectrumGraphsConnectedOWR16633Problem008Wanted

/-- A finite simple graph, as a graph on `Fin n` for some `n`. -/
abbrev FinGraph : Type := Σ n : ℕ, SimpleGraph (Fin n)

/-- The disjoint union `G ⊔ H`, on `Fin (n + m)`. -/
def disjointUnion (G H : FinGraph) : FinGraph :=
  ⟨G.1 + H.1, (G.2.sum H.2).map finSumFinEquiv.toEmbedding⟩

/-- The strong product `G ⊠ H`, on `Fin (n * m)`: distinct pairs `(u, v)`, `(u', v')` are adjacent
when `u = u'` or `u u'` is an edge of `G`, and `v = v'` or `v v'` is an edge of `H`. -/
def strongProduct (G H : FinGraph) : FinGraph :=
  ⟨G.1 * H.1, (SimpleGraph.fromRel fun p q : Fin G.1 × Fin H.1 =>
      (p.1 = q.1 ∨ G.2.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ H.2.Adj p.2 q.2)).map
    finProdFinEquiv.toEmbedding⟩

/-- `G ≤ H` in Zuiddam's preorder (Oberwolfach Report 50/2018, p. 3005): there is a map
`h : V(G) → V(H)` sending distinct non-adjacent vertices to distinct non-adjacent vertices. -/
def CohomLE (G H : FinGraph) : Prop :=
  ∃ h : Fin G.1 → Fin H.1, ∀ u v, u ≠ v → ¬ G.2.Adj u v → h u ≠ h v ∧ ¬ H.2.Adj (h u) (h v)

/-- The one-vertex graph `K₁`. -/
def oneVertex : FinGraph := ⟨1, ⊥⟩

/-- The asymptotic spectrum of graphs `Δ`: the graph parameters that are additive under disjoint
union, multiplicative under the strong product, monotone under `CohomLE` and normalized by
`f(K₁) = 1`, as a subspace of `FinGraph → ℝ` with the topology of pointwise convergence. -/
def asymptoticSpectrum : Set (FinGraph → ℝ) :=
  {f | (∀ G H, f (disjointUnion G H) = f G + f H) ∧ (∀ G H, f (strongProduct G H) = f G * f H) ∧
    (∀ G H, CohomLE G H → f G ≤ f H) ∧ f oneVertex = 1}

/-- The first open problem of Schrijver's abstract (Oberwolfach Report 50/2018, p. 3005): the
asymptotic spectrum of graphs `Δ` is connected. -/
def asymptoticSpectrumConnected : Prop :=
  IsConnected asymptoticSpectrum

/-- A finite vertex type with the reflexive closure of graph adjacency. -/
private structure RelGraph where
  V : Type
  finite : Fintype V
  rel : V → V → Prop
  refl : ∀ x, rel x x
  symm : ∀ ⦃x y⦄, rel x y → rel y x

private instance instFintypeVertex (X : RelGraph) : Fintype X.V := X.finite

private abbrev RelGraph.ofFin (G : FinGraph) : RelGraph :=
  ⟨Fin G.1, inferInstance, fun x y => x = y ∨ G.2.Adj x y,
    fun _ => Or.inl rfl,
    fun {_ _} h => h.elim (Or.inl ∘ Eq.symm) (fun h => Or.inr h.symm)⟩

private noncomputable abbrev RelGraph.encode (X : RelGraph) : FinGraph :=
  ⟨Fintype.card X.V, (SimpleGraph.fromRel X.rel).map (Fintype.equivFin X.V).toEmbedding⟩

private lemma compat_fromRel {X : RelGraph} (x y : X.V) :
    (x = y ∨ (SimpleGraph.fromRel X.rel).Adj x y) ↔ X.rel x y := by
  change (x = y ∨ x ≠ y ∧ (X.rel x y ∨ X.rel y x)) ↔ _
  constructor
  · rintro (rfl | ⟨_, h | h⟩)
    · exact X.refl _
    · exact h
    · exact X.symm h
  · intro h
    by_cases e : x = y
    · exact Or.inl e
    · exact Or.inr ⟨e, Or.inl h⟩

private lemma map_compat {V W : Type} (G : SimpleGraph V) (e : V ≃ W) (x y : V) :
    (e x = e y ∨ (G.map e.toEmbedding).Adj (e x) (e y)) ↔ (x = y ∨ G.Adj x y) :=
  or_congr e.apply_eq_iff_eq (SimpleGraph.map_adj_apply (f := e.toEmbedding))

private lemma encode_compat (X : RelGraph) (x y : X.V) :
    (RelGraph.ofFin X.encode).rel (Fintype.equivFin X.V x) (Fintype.equivFin X.V y) ↔
      X.rel x y := by
  exact (map_compat _ _ x y).trans (compat_fromRel (X := X) x y)

private lemma cohom_iff (G H : FinGraph) :
    CohomLE G H ↔ ∃ h : Fin G.1 → Fin H.1, ∀ x y,
      (RelGraph.ofFin H).rel (h x) (h y) → (RelGraph.ofFin G).rel x y := by
  classical
  unfold CohomLE
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun x y hxy => ?_⟩
    by_contra hn
    have h := hh x y (fun e => hn (Or.inl e)) (fun a => hn (Or.inr a))
    exact hxy.elim h.1 h.2
  · rintro ⟨h, hh⟩
    exact ⟨h, fun x y he ha => ⟨fun e => (hh x y (Or.inl e)).elim he ha,
      fun a => (hh x y (Or.inr a)).elim he ha⟩⟩

private abbrev RelGraph.IsIso {X Y : RelGraph} (e : X.V ≃ Y.V) : Prop :=
  ∀ x y, Y.rel (e x) (e y) ↔ X.rel x y

private abbrev RelGraph.empty : RelGraph :=
  ⟨Fin 0, inferInstance, Eq, Eq.refl, fun {_ _} h => h.symm⟩

private abbrev RelGraph.discrete (n : ℕ) : RelGraph :=
  ⟨Fin n, inferInstance, Eq, Eq.refl, fun {_ _} h => h.symm⟩

private abbrev RelGraph.prod (X Y : RelGraph) : RelGraph :=
  ⟨X.V × Y.V, inferInstance, fun x y => X.rel x.1 y.1 ∧ Y.rel x.2 y.2,
    fun _ => ⟨X.refl _, Y.refl _⟩, fun {_ _} h => ⟨X.symm h.1, Y.symm h.2⟩⟩

private abbrev RelGraph.sum (X Y : RelGraph) : RelGraph :=
  ⟨X.V ⊕ Y.V, inferInstance,
    fun x y => match x, y with
      | .inl x, .inl y => X.rel x y
      | .inr x, .inr y => Y.rel x y
      | _, _ => False,
    fun x => by cases x <;> first | exact X.refl _ | exact Y.refl _,
    fun {x y} h => by cases x <;> cases y
                      · exact X.symm h
                      · exact h
                      · exact h
                      · exact Y.symm h⟩

private abbrev RelGraph.sub (X : RelGraph) (S : Set X.V) [Fintype S] : RelGraph :=
  ⟨S, inferInstance, fun x y => X.rel x.1 y.1, fun _ => X.refl _, fun {_ _} h => X.symm h⟩

private abbrev RelGraph.sigma {ι : Type} [Fintype ι] (X : ι → RelGraph) : RelGraph :=
  ⟨Σ i, (X i).V, inferInstance,
    fun x y => ∃ h : x.1 = y.1, (X y.1).rel (h ▸ x.2) y.2,
    fun _ => ⟨rfl, (X _).refl _⟩,
    fun {x y} ⟨h, hr⟩ => by
      obtain ⟨i,x⟩ := x
      obtain ⟨j,y⟩ := y
      dsimp at h
      subst j
      exact ⟨rfl, (X i).symm hr⟩⟩

private noncomputable abbrev RelGraph.power (X : RelGraph) (I : Type) [Fintype I] : RelGraph :=
  by
    classical
    exact ⟨I → X.V, inferInstance, fun x y => ∀ i, X.rel (x i) (y i),
      fun _ _ => X.refl _, fun {_ _} h i => X.symm (h i)⟩

private lemma ofFin_union_iso (G H : FinGraph) :
    RelGraph.IsIso (X := (RelGraph.ofFin G).sum (RelGraph.ofFin H))
      (Y := RelGraph.ofFin (disjointUnion G H)) finSumFinEquiv := by
  intro x y
  refine (map_compat _ finSumFinEquiv x y).trans ?_
  cases x <;> cases y <;> simp

private lemma ofFin_prod_iso (G H : FinGraph) :
    RelGraph.IsIso (X := (RelGraph.ofFin G).prod (RelGraph.ofFin H))
      (Y := RelGraph.ofFin (strongProduct G H)) finProdFinEquiv := by
  intro x y
  exact (map_compat _ finProdFinEquiv x y).trans
    (compat_fromRel (X := (RelGraph.ofFin G).prod (RelGraph.ofFin H)) x y)

private structure Spectral (f : RelGraph → ℝ) : Prop where
  mono : ∀ {X Y}, (∃ h : X.V → Y.V, ∀ x y, Y.rel (h x) (h y) → X.rel x y) → f X ≤ f Y
  add : ∀ X Y, f (X.sum Y) = f X + f Y
  mul : ∀ X Y, f (X.prod Y) = f X * f Y
  one : f (RelGraph.discrete 1) = 1

private lemma le_of_iso {f : RelGraph → ℝ} {X Y : RelGraph} (hf : Spectral f)
    (e : X.V ≃ Y.V) (he : RelGraph.IsIso e) : f X = f Y := by
  apply le_antisymm (hf.mono ⟨e, fun x y => (he x y).mp⟩)
  refine hf.mono ⟨e.symm, fun x y h => ?_⟩
  simpa using (he (e.symm x) (e.symm y)).mpr h

private noncomputable def liftPoint (f : FinGraph → ℝ) (X : RelGraph) : ℝ := f X.encode

private lemma lift_mono {f : FinGraph → ℝ} (hf : f ∈ asymptoticSpectrum) {X Y : RelGraph}
    (h : X.V → Y.V) (hh : ∀ x y, Y.rel (h x) (h y) → X.rel x y) :
    liftPoint f X ≤ liftPoint f Y := by
  let ex := Fintype.equivFin X.V
  let ey := Fintype.equivFin Y.V
  apply hf.2.2.1
  refine (cohom_iff _ _).mpr ⟨fun x => ey (h (ex.symm x)), fun x y hxy => ?_⟩
  have hr := hh _ _ ((encode_compat Y _ _).mp hxy)
  simpa [ex] using (encode_compat X _ _).mpr hr

private lemma lift_iso {f : FinGraph → ℝ} (hf : f ∈ asymptoticSpectrum) {X Y : RelGraph}
    (e : X.V ≃ Y.V) (he : RelGraph.IsIso e) :
    liftPoint f X = liftPoint f Y := by
  apply le_antisymm (lift_mono hf e (fun x y => (he x y).mp))
  apply lift_mono hf e.symm
  intro x y hh
  simpa using (he (e.symm x) (e.symm y)).mpr hh

private lemma lift_ofFin {f : FinGraph → ℝ} (hf : f ∈ asymptoticSpectrum) (G : FinGraph) :
    liftPoint f (RelGraph.ofFin G) = f G := by
  apply le_antisymm
  · apply hf.2.2.1
    refine (cohom_iff _ _).mpr ⟨(Fintype.equivFin (Fin G.1)).symm, fun x y hh => ?_⟩
    simpa using (encode_compat (RelGraph.ofFin G) _ _).mpr hh
  · exact hf.2.2.1 _ _ ((cohom_iff _ _).mpr ⟨_, fun _ _ => (encode_compat _ _ _).mp⟩)

private lemma spectral_lift {f : FinGraph → ℝ} (hf : f ∈ asymptoticSpectrum) :
    Spectral (liftPoint f) where
  mono := fun ⟨h, hh⟩ => lift_mono hf h hh
  add X Y := by
    trans liftPoint f (RelGraph.ofFin (disjointUnion X.encode Y.encode))
    · apply lift_iso hf ((Equiv.sumCongr (Fintype.equivFin X.V) (Fintype.equivFin Y.V)).trans
        finSumFinEquiv)
      intro x y
      refine (ofFin_union_iso X.encode Y.encode _ _).trans ?_
      cases x <;> cases y
      · exact encode_compat X _ _
      · rfl
      · rfl
      · exact encode_compat Y _ _
    · rw [lift_ofFin hf, hf.1]
      rfl
  mul X Y := by
    trans liftPoint f (RelGraph.ofFin (strongProduct X.encode Y.encode))
    · apply lift_iso hf ((Equiv.prodCongr (Fintype.equivFin X.V) (Fintype.equivFin Y.V)).trans
        finProdFinEquiv)
      intro x y
      exact (ofFin_prod_iso X.encode Y.encode _ _).trans
        (and_congr (encode_compat X _ _) (encode_compat Y _ _))
    · rw [lift_ofFin hf, hf.2.1]
      rfl
  one := by
    have hi : RelGraph.IsIso (X := RelGraph.discrete 1) (Y := RelGraph.ofFin oneVertex)
        (Equiv.refl _) := fun x y => by
      change (x = y ∨ False) ↔ x = y
      simp
    rw [lift_iso hf _ hi, lift_ofFin hf, hf.2.2.2]

private lemma of_spectral {f : RelGraph → ℝ} (hf : Spectral f) :
    (fun G => f (RelGraph.ofFin G)) ∈ asymptoticSpectrum := by
  refine ⟨fun G H => ?_, fun G H => ?_, fun G H h => hf.mono ((cohom_iff G H).mp h), ?_⟩
  · rw [← hf.add, le_of_iso hf _ (ofFin_union_iso G H)]
  · rw [← hf.mul, le_of_iso hf _ (ofFin_prod_iso G H)]
  · have hi : RelGraph.IsIso (X := RelGraph.ofFin oneVertex) (Y := RelGraph.discrete 1)
        (Equiv.refl _) := fun x y => by
      change x = y ↔ (x = y ∨ False)
      simp
    exact (le_of_iso hf _ hi).trans hf.one

private lemma empty_eval {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph) [IsEmpty X.V] :
    f X = 0 := by
  let e : (X.sum X).V ≃ X.V := Equiv.equivOfIsEmpty _ _
  have h := le_of_iso hf e (fun x => isEmptyElim x)
  rw [hf.add] at h
  linarith

private lemma nonneg_eval {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph) : 0 ≤ f X := by
  rw [← empty_eval hf RelGraph.empty]
  exact hf.mono ⟨isEmptyElim, fun x => isEmptyElim x⟩

private lemma one_le_eval {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph) (x : X.V) :
    1 ≤ f X := by
  rw [← hf.one]
  exact hf.mono ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩

private lemma discrete_eval {f : RelGraph → ℝ} (hf : Spectral f) (n : ℕ) :
    f (RelGraph.discrete n) = n := by
  induction n with
  | zero => simpa using empty_eval hf RelGraph.empty
  | succ n ih =>
    have he : RelGraph.IsIso
        (X := (RelGraph.discrete n).sum (RelGraph.discrete 1))
        (Y := RelGraph.discrete (n + 1)) finSumFinEquiv := by
      intro x y
      refine finSumFinEquiv.apply_eq_iff_eq.trans ?_
      cases x <;> cases y <;> simp
    rw [← le_of_iso hf _ he, hf.add, hf.one, ih, Nat.cast_succ]

private lemma eval_le_card {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph) :
    f X ≤ Fintype.card X.V := by
  rw [← discrete_eval hf]
  refine hf.mono ⟨Fintype.equivFin X.V, fun x y h => ?_⟩
  rw [(Fintype.equivFin X.V).injective h]
  exact X.refl _

private lemma sigma_iso {ι κ : Type} [Fintype ι] [Fintype κ] {X : ι → RelGraph}
    {Y : κ → RelGraph} (e : ι ≃ κ) (b : ∀ i, (X i).V ≃ (Y (e i)).V)
    (hb : ∀ i, RelGraph.IsIso (b i)) :
    RelGraph.IsIso (X := RelGraph.sigma X) (Y := RelGraph.sigma Y) (Equiv.sigmaCongr e b) := by
  classical
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j
    change (∃ h : e i = e i, (Y (e i)).rel (h ▸ b i x) (b i y)) ↔
      ∃ h : i = i, (X i).rel (h ▸ x) y
    simpa using hb i x y
  · exact iff_of_false (fun he => h (e.injective he.choose)) (fun he => h he.choose)

private lemma sigma_eval {f : RelGraph → ℝ} (hf : Spectral f) {ι : Type} [Fintype ι]
    (X : ι → RelGraph) : f (RelGraph.sigma X) = ∑ i, f (X i) := by
  classical
  revert X
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ X : ι → RelGraph, f (RelGraph.sigma X) = ∑ i, f (X i)) ?_ ?_ ?_ ι
  · intro α β _ e ih X
    let instLocalAuto1 : Fintype α := Fintype.ofEquiv β e.symm
    rw [← le_of_iso hf _ (sigma_iso (X := X ∘ e) (Y := X) e
      (fun _ => Equiv.refl _) (fun _ _ _ => Iff.rfl)), ih]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · intro X
    rw [empty_eval hf, Finset.univ_eq_empty, Finset.sum_empty]
  · intro α _ ih X
    let Z := RelGraph.sigma (X ∘ some)
    let e : ((X none).sum Z).V ≃ (RelGraph.sigma X).V :=
      { toFun := fun x => match x with
          | .inl v => ⟨none, v⟩
          | .inr ⟨i,v⟩ => ⟨some i, v⟩
        invFun := fun x => match x with
          | ⟨none, v⟩ => .inl v
          | ⟨some i, v⟩ => .inr ⟨i, v⟩
        left_inv := fun x => by rcases x with v | ⟨i,v⟩ <;> rfl
        right_inv := fun ⟨i,v⟩ => by cases i <;> rfl }
    have he : RelGraph.IsIso (X := (X none).sum Z) (Y := RelGraph.sigma X) e := by
      rintro (x | ⟨i,x⟩) (y | ⟨j,y⟩)
      · change (∃ h : (none : Option α) = none, (X none).rel (h ▸ x) y) ↔ (X none).rel x y
        simp
      · change (∃ h : (none : Option α) = some j, (X (some j)).rel (h ▸ x) y) ↔ False
        simp
      · change (∃ h : some i = (none : Option α), (X none).rel (h ▸ x) y) ↔ False
        simp
      · by_cases h : i = j
        · subst j
          change (∃ h : some i = some i, (X (some i)).rel (h ▸ x) y) ↔
            ∃ h : i = i, (X (some i)).rel (h ▸ x) y
          simp
        · exact iff_of_false (fun he => h (Option.some.inj he.choose)) (fun he => h he.choose)
    rw [← le_of_iso hf _ he, hf.add, ih, Fintype.sum_option]
    rfl

private lemma subset_eval {f : RelGraph → ℝ} (hf : Spectral f) {X : RelGraph}
    (S : Set X.V) [Fintype S] : f (X.sub S) ≤ f X :=
  hf.mono ⟨Subtype.val, fun _ _ h => h⟩

private lemma cover_eval {f : RelGraph → ℝ} (hf : Spectral f) {X : RelGraph} {ι : Type}
    [Fintype ι] (Y : ι → RelGraph) (h : X.V → Σ i, (Y i).V)
    (hh : ∀ x y, (RelGraph.sigma Y).rel (h x) (h y) → X.rel x y) :
    f X ≤ ∑ i, f (Y i) := by
  rw [← sigma_eval hf]
  exact hf.mono ⟨h, hh⟩

open scoped BigOperators

/-- Feasible vertex weights for the fractional clique cover dual. -/
private def packing (X : RelGraph) : Set (X.V → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧
    ∀ C : Finset X.V, (∀ x ∈ C, ∀ y ∈ C, X.rel x y) → ∑ x ∈ C, w x ≤ 1}

private lemma packing_closed (X : RelGraph) : IsClosed (packing X) := by
  classical
  change IsClosed ({w : X.V → ℝ | ∀ x, 0 ≤ w x} ∩
    {w | ∀ C : Finset X.V, (∀ x ∈ C, ∀ y ∈ C, X.rel x y) → ∑ x ∈ C, w x ≤ 1})
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun C => isClosed_iInter fun _ =>
      isClosed_le (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const

private lemma zero_packing (X : RelGraph) : (0 : X.V → ℝ) ∈ packing X :=
  ⟨by simp, by simp⟩

private lemma packing_compact (X : RelGraph) : IsCompact (packing X) := by
  classical
  apply (isCompact_Icc (α := X.V → ℝ) (a := 0) (b := 1)).of_isClosed_subset
    (packing_closed X)
  intro w hw
  refine ⟨hw.1, fun x => ?_⟩
  have h := hw.2 {x} (by simp [X.refl])
  simpa using h

private lemma exists_max_packing (X : RelGraph) :
    ∃ w ∈ packing X, ∀ z ∈ packing X, (∑ x, z x) ≤ ∑ x, w x := by
  exact (packing_compact X).exists_isMaxOn ⟨0, zero_packing X⟩
    (continuous_finsetSum _ fun x _ => continuous_apply x).continuousOn

private noncomputable def fracWeight (X : RelGraph) : X.V → ℝ :=
  (exists_max_packing X).choose

private noncomputable def fractionalCover (X : RelGraph) : ℝ := ∑ x, fracWeight X x

private lemma fracWeight_valid (X : RelGraph) : fracWeight X ∈ packing X :=
  (exists_max_packing X).choose_spec.1

private lemma packing_le (X : RelGraph) {w : X.V → ℝ} (hw : w ∈ packing X) :
    (∑ x, w x) ≤ fractionalCover X :=
  (exists_max_packing X).choose_spec.2 w hw

private lemma fractionalCover_nonneg (X : RelGraph) : 0 ≤ fractionalCover X :=
  Finset.sum_nonneg fun x _ => (fracWeight_valid X).1 x

private lemma packing_mono (X Y : RelGraph) (h : X.V → Y.V)
    (hh : ∀ x y, Y.rel (h x) (h y) → X.rel x y) :
    fractionalCover X ≤ fractionalCover Y := by
  classical
  let w := fracWeight X
  let z (y : Y.V) := ∑ x ∈ Finset.univ.filter (fun x => h x = y), w x
  have hz : z ∈ packing Y := by
    refine ⟨fun y => Finset.sum_nonneg fun x _ => (fracWeight_valid X).1 x, ?_⟩
    intro C hC
    have he : (∑ y ∈ C, z y) = ∑ x ∈ Finset.univ.filter (fun x => h x ∈ C), w x :=
      Finset.sum_fiberwise_eq_sum_filter _ _ _ _
    rw [he]
    apply (fracWeight_valid X).2
    intro x hx y hy
    exact hh x y (hC _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2)
  have he : (∑ y, z y) = ∑ x, w x := by
    simpa using (Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ h w)
  exact he.ge.trans (packing_le Y hz)

private lemma packing_one : fractionalCover (RelGraph.discrete 1) = 1 := by
  classical
  let X := RelGraph.discrete 1
  have hw : (fun _ : X.V => (1 : ℝ)) ∈ packing X := by
    refine ⟨fun _ => zero_le_one, fun C _ => ?_⟩
    simpa using (show (C.card : ℝ) ≤ 1 by
      exact_mod_cast (Finset.card_le_univ C : C.card ≤ Fintype.card (Fin 1)))
  apply le_antisymm
  · have h := (fracWeight_valid X).2 Finset.univ (fun x _ y _ => Subsingleton.elim x y)
    exact h
  · simpa using packing_le X hw

private lemma restrict_sum_eval {X Y : RelGraph} (w : (X.sum Y).V → ℝ) :
    (∑ z, w z) = (∑ x, w (.inl x)) + ∑ y, w (.inr y) :=
  Fintype.sum_sum_type w

private lemma packing_add (X Y : RelGraph) :
    fractionalCover (X.sum Y) = fractionalCover X + fractionalCover Y := by
  classical
  let Z := X.sum Y
  let w := fracWeight Z
  have hw := fracWeight_valid Z
  have hleft : (w ∘ Sum.inl) ∈ packing X := by
    refine ⟨fun _ => hw.1 _, fun C hC => ?_⟩
    have h := hw.2 (C.map Function.Embedding.inl) (by
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hC x hx y hy)
    rw [Finset.sum_map] at h
    exact h
  have hright : (w ∘ Sum.inr) ∈ packing Y := by
    refine ⟨fun _ => hw.1 _, fun C hC => ?_⟩
    have h := hw.2 (C.map Function.Embedding.inr) (by
      intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hC x hx y hy)
    rw [Finset.sum_map] at h
    exact h
  apply le_antisymm
  · rw [fractionalCover, restrict_sum_eval]
    exact add_le_add (packing_le X hleft) (packing_le Y hright)
  · let a := fracWeight X
    let b := fracWeight Y
    let z : Z.V → ℝ := Sum.elim a b
    have hz : z ∈ packing Z := by
      refine ⟨fun x => by cases x <;> first
        | exact (fracWeight_valid X).1 _
        | exact (fracWeight_valid Y).1 _, fun C hC => ?_⟩
      by_cases h : ∃ x : X.V, Sum.inl x ∈ C
      · let D := Finset.univ.filter (fun x : X.V => Sum.inl x ∈ C)
        have hd : D.map Function.Embedding.inl = C := by
          ext x
          cases x with
          | inl x => simp [D]
          | inr y =>
            have hn : Sum.inr y ∉ C := by
              obtain ⟨x,hx⟩ := h
              exact fun hy => hC _ hx _ hy
            simp [D, hn]
        rw [← hd, Finset.sum_map]
        exact (fracWeight_valid X).2 D
          (fun x hx y hy => hC _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2)
      · let D := Finset.univ.filter (fun y : Y.V => Sum.inr y ∈ C)
        have hd : D.map Function.Embedding.inr = C := by
          ext x
          cases x with
          | inl x =>
            have hn : Sum.inl x ∉ C := fun hx => h ⟨x,hx⟩
            simp [D, hn]
          | inr y => simp [D]
        rw [← hd, Finset.sum_map]
        exact (fracWeight_valid Y).2 D
          (fun x hx y hy => hC _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2)
    have h := packing_le Z hz
    rw [restrict_sum_eval (X := X) (Y := Y)] at h
    exact h

private lemma pack_prod_lower (X Y : RelGraph) :
    fractionalCover X * fractionalCover Y ≤ fractionalCover (X.prod Y) := by
  classical
  let Z := X.prod Y
  let a := fracWeight X
  let b := fracWeight Y
  let z (p : Z.V) := a p.1 * b p.2
  have az := fracWeight_valid X
  have bz := fracWeight_valid Y
  have hn (p : Z.V) : 0 ≤ z p := mul_nonneg (az.1 _) (bz.1 _)
  have hz : z ∈ packing Z := by
    refine ⟨hn, fun C hC => ?_⟩
    let D := C.image Prod.fst
    let E := C.image Prod.snd
    have hD : ∀ x ∈ D, ∀ y ∈ D, X.rel x y := by
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact (hC p hp q hq).1
    have hE : ∀ x ∈ E, ∀ y ∈ E, Y.rel x y := by
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact (hC p hp q hq).2
    have hs : C ⊆ D ×ˢ E := fun p hp => Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc
      ∑ p ∈ C, z p ≤ ∑ p ∈ D ×ˢ E, z p :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => hn p
      _ = (∑ x ∈ D, a x) * ∑ y ∈ E, b y := by
        rw [Finset.sum_product, Finset.sum_mul]
        simp only [z, Finset.mul_sum]
      _ ≤ 1 * 1 := mul_le_mul (az.2 _ hD) (bz.2 _ hE)
        (Finset.sum_nonneg fun y _ => bz.1 y) zero_le_one
      _ = 1 := one_mul _
  calc
    _ = ∑ p : X.V × Y.V, z p := by
      rw [Fintype.sum_prod_type, fractionalCover, fractionalCover, Finset.sum_mul]
      simp only [z, a, b, Finset.mul_sum]
    _ ≤ _ := packing_le Z hz

private lemma pack_prod_upper (X Y : RelGraph) :
    fractionalCover (X.prod Y) ≤ fractionalCover X * fractionalCover Y := by
  classical
  let Z := X.prod Y
  let w := fracWeight Z
  have hw := fracWeight_valid Z
  let b := fractionalCover Y
  have hb := fractionalCover_nonneg Y
  have hrow (C : Finset X.V) (hC : ∀ x ∈ C, ∀ y ∈ C, X.rel x y) :
      (∑ y : Y.V, ∑ x ∈ C, w (x,y)) ≤ b := by
    apply packing_le Y
    refine ⟨fun y => Finset.sum_nonneg fun x _ => hw.1 (x,y), fun D hD => ?_⟩
    rw [Finset.sum_comm]
    exact (Finset.sum_product C D (fun p => w p)) ▸
      hw.2 (C ×ˢ D) (fun p hp q hq => by
        obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp
        obtain ⟨hq1,hq2⟩ := Finset.mem_product.mp hq
        exact ⟨hC _ hp1 _ hq1, hD _ hp2 _ hq2⟩)
  by_cases h : b = 0
  · have hz (x : X.V) : (∑ y : Y.V, w (x,y)) = 0 := by
      have hle := hrow {x} (by simp [X.refl])
      apply le_antisymm
      · simpa [h] using hle
      · exact Finset.sum_nonneg fun y _ => hw.1 (x,y)
    change (∑ p : X.V × Y.V, w p) ≤ fractionalCover X * b
    rw [Fintype.sum_prod_type, h, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun x _ => hz x)
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
    let a (x : X.V) := (∑ y : Y.V, w (x,y)) / b
    have ha : a ∈ packing X := by
      refine ⟨fun x => div_nonneg (Finset.sum_nonneg fun y _ => hw.1 (x,y)) hb, fun C hC => ?_⟩
      simp only [a, ← Finset.sum_div]
      apply (div_le_iff₀ hb').mpr
      rw [one_mul, Finset.sum_comm]
      exact hrow C hC
    have hh := packing_le X ha
    simp only [a, ← Finset.sum_div] at hh
    change (∑ p : X.V × Y.V, w p) ≤ fractionalCover X * b
    rw [Fintype.sum_prod_type]
    exact (div_le_iff₀ hb').mp hh

private lemma fractionalCover_spectral : Spectral fractionalCover where
  mono := fun ⟨h, hh⟩ => packing_mono _ _ h hh
  add := packing_add
  mul X Y := le_antisymm (pack_prod_upper X Y) (pack_prod_lower X Y)
  one := packing_one

private lemma spectrum_nonempty : asymptoticSpectrum.Nonempty :=
  ⟨_, of_spectral fractionalCover_spectral⟩

/-- The counts of each letter in a word on a finite coordinate set. -/
private noncomputable def histogram {I V : Type} [Fintype I] (w : I → V) (v : V) : ℕ := by
  classical
  exact Fintype.card {i : I // w i = v}

private lemma histogram_equiv {I J V : Type} [Fintype I] [Fintype J]
    {u : I → V} {v : J → V} (e : I ≃ J) (h : ∀ i, v (e i) = u i) :
    histogram u = histogram v := by
  classical
  funext a
  unfold histogram
  exact Fintype.card_congr (e.subtypeEquiv fun i => by rw [h])

private lemma equiv_of_histogram {I J V : Type} [Fintype I] [Fintype J]
    {u : I → V} {v : J → V} (h : histogram u = histogram v) :
    ∃ e : I ≃ J, ∀ i, v (e i) = u i := by
  classical
  let e (a : V) : {i : I // u i = a} ≃ {j : J // v j = a} :=
    Fintype.equivOfCardEq (congrFun h a)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private lemma histogram_comp {I V W : Type} [Fintype I] {u v : I → V}
    (h : histogram u = histogram v) (g : V → W) :
    histogram (g ∘ u) = histogram (g ∘ v) := by
  obtain ⟨e, he⟩ := equiv_of_histogram h
  exact histogram_equiv e fun i => congrArg g (he i)

private noncomputable abbrev wordClass (X : RelGraph) {I : Type} [Fintype I]
    (w : I → X.V) : RelGraph := by
  classical
  exact (X.power I).sub {u | histogram u = histogram w}

private noncomputable def wordClass_point {X : RelGraph} {I : Type} [Fintype I] (w : I → X.V) :
    (wordClass X w).V := ⟨w, rfl⟩

private lemma wordClass_mono {f : RelGraph → ℝ} (hf : Spectral f) {X Y : RelGraph}
    {I : Type} [Fintype I] (h : X.V → Y.V)
    (hh : ∀ x y, Y.rel (h x) (h y) → X.rel x y) (w : I → X.V) :
    f (wordClass X w) ≤ f (wordClass Y (h ∘ w)) := by
  exact hf.mono ⟨fun u => ⟨h ∘ u.1, histogram_comp u.2 h⟩, fun u v hp i => hh _ _ (hp i)⟩

private lemma wordClass_coordinates {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph)
    {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (w : I → X.V) :
    f (wordClass X w) = f (wordClass X (w ∘ e.symm)) := by
  let a : (I → X.V) ≃ (J → X.V) := Equiv.arrowCongr e (Equiv.refl _)
  let b : (wordClass X w).V ≃ (wordClass X (w ∘ e.symm)).V :=
    a.subtypeEquiv fun u => by
      change histogram u = histogram w ↔ histogram (u ∘ e.symm) = histogram (w ∘ e.symm)
      rw [← histogram_equiv (u := u) (v := u ∘ e.symm) e
        (fun i => congrArg u (e.symm_apply_apply i)),
        ← histogram_equiv (u := w) (v := w ∘ e.symm) e
        (fun i => congrArg w (e.symm_apply_apply i))]
  exact le_of_iso hf b fun u v =>
    ⟨fun h i => by simpa [a, b] using h (e i), fun h j => h (e.symm j)⟩

private lemma wordClass_transitive (X : RelGraph) {I : Type} [Fintype I] (w : I → X.V)
    (u v : (wordClass X w).V) :
    ∃ e : Equiv.Perm (wordClass X w).V, RelGraph.IsIso
      (X := wordClass X w) (Y := wordClass X w) e ∧ e u = v := by
  obtain ⟨e, he⟩ := equiv_of_histogram (v.2.trans u.2.symm)
  let a : Equiv.Perm (I → X.V) := Equiv.arrowCongr e.symm (Equiv.refl _)
  let b : Equiv.Perm (wordClass X w).V :=
    a.subtypeEquiv fun x => by
      change histogram x = histogram w ↔ histogram (x ∘ e) = histogram w
      rw [histogram_equiv (u := x ∘ e) (v := x) e (fun _ => rfl)]
  refine ⟨b, ?_, Subtype.ext (funext he)⟩
  exact fun x y => ⟨fun h i => by simpa [b, a] using h (e.symm i), fun h i => h (e i)⟩

private lemma wordClass_concat {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph)
    {I J : Type} [Fintype I] [Fintype J] (w : I → X.V) (z : J → X.V) :
    f (wordClass X w) * f (wordClass X z) ≤ f (wordClass X (Sum.elim w z)) := by
  rw [← hf.mul]
  apply hf.mono
  let h (p : (wordClass X w).V × (wordClass X z).V) :
      (wordClass X (Sum.elim w z)).V :=
    ⟨Sum.elim p.1.1 p.2.1, by
      obtain ⟨e, he⟩ := equiv_of_histogram p.1.2
      obtain ⟨d, hd⟩ := equiv_of_histogram p.2.2
      exact histogram_equiv (Equiv.sumCongr e d) (fun i =>
        Sum.recOn i (fun j => he j) (fun j => hd j))⟩
  exact ⟨h, fun _ _ hp => ⟨fun i => hp (.inl i), fun j => hp (.inr j)⟩⟩

private lemma wordClass_product_le {f : RelGraph → ℝ} (hf : Spectral f)
    (X Y : RelGraph) {I : Type} [Fintype I] (w : I → (X.prod Y).V) :
    f (wordClass (X.prod Y) w) ≤
      f (wordClass X (Prod.fst ∘ w)) * f (wordClass Y (Prod.snd ∘ w)) := by
  rw [← hf.mul]
  exact hf.mono
    ⟨fun u => (⟨Prod.fst ∘ u.1, histogram_comp u.2 Prod.fst⟩,
      ⟨Prod.snd ∘ u.1, histogram_comp u.2 Prod.snd⟩), fun _ _ h i => ⟨h.1 i, h.2 i⟩⟩

private lemma power_eval_of {f : RelGraph → ℝ}
    (hi : ∀ ⦃A B : RelGraph⦄ (e : A.V ≃ B.V), RelGraph.IsIso (X := A) (Y := B) e →
      f A = f B) (hm : ∀ X Y, f (X.prod Y) = f X * f Y)
    (ho : f (RelGraph.discrete 1) = 1) (X : RelGraph) (n : ℕ) :
    f (X.power (Fin n)) = (f X) ^ n := by
  induction n with
  | zero =>
    let e : (X.power (Fin 0)).V ≃ (RelGraph.discrete 1).V :=
      Equiv.ofUnique _ _
    have he : RelGraph.IsIso (X := X.power (Fin 0)) (Y := RelGraph.discrete 1) e :=
      fun _ _ => ⟨fun _ i => Fin.elim0 i, fun _ => Subsingleton.elim _ _⟩
    rw [pow_zero, hi e he, ho]
  | succ n ih =>
    let e : (X.power (Fin (n + 1))).V ≃ (X.prod (X.power (Fin n))).V :=
      { toFun := fun p => (p 0, fun i => p i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun p => funext fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun ⟨x,p⟩ => by simp }
    have he : RelGraph.IsIso (X := X.power (Fin (n + 1)))
        (Y := X.prod (X.power (Fin n))) e :=
      fun _ _ => ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩
    rw [hi e he, hm, ih, pow_succ']

private lemma power_eval {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph) (n : ℕ) :
    f (X.power (Fin n)) = (f X) ^ n :=
  power_eval_of (fun {_ _} e => le_of_iso hf e) hf.mul hf.one X n

/-- The number of possible profiles is polynomial in word length for each fixed alphabet. -/
private noncomputable def profile {n : ℕ} {V : Type}
    (w : Fin n → V) (v : V) : Fin (n + 1) := by
  classical
  exact ⟨histogram w v, Nat.lt_succ_of_le (by
    have h := Fintype.card_subtype_le (fun i => w i = v)
    rwa [Fintype.card_fin] at h)⟩

private lemma profile_eq_iff {n : ℕ} {V : Type} {w z : Fin n → V} :
    profile w = profile z ↔ histogram w = histogram z :=
  ⟨fun h => funext fun v => congrArg Fin.val (congrFun h v),
    fun h => funext fun v => Fin.ext (congrFun h v)⟩

/-- A finite collection of events of uniformly positive density can be hit simultaneously. -/
private lemma exists_hits {A V : Type} [Fintype A] [Fintype V] [Nonempty A]
    (T : V → Set A) [∀ v, Fintype (T v)] (K k : ℕ) (hK : 0 < K)
    (hd : ∀ v, Fintype.card A ≤ K * Fintype.card (T v))
    (hk : (Fintype.card V : ℝ) * Real.exp (-(k : ℝ) / K) < 1) :
    ∃ a : Fin k → A, ∀ v, ∃ j, a j ∈ T v := by
  classical
  by_contra! hn
  let v (a : Fin k → A) := (hn a).choose
  let h (a : Fin k → A) : Σ x : V, Fin k → {b : A // b ∉ T x} :=
    ⟨v a, fun j => ⟨a j, (hn a).choose_spec j⟩⟩
  have hi : Function.Injective h := by
    intro a b hab
    have he : (fun q : Σ x : V, Fin k → {b : A // b ∉ T x} =>
        fun j => (q.2 j).1) (h a) = (fun q j => (q.2 j).1) (h b) :=
      congrArg (fun q j => (q.2 j).1) hab
    exact he
  have hc := Fintype.card_le_of_injective h hi
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hc
  have hAK : ∀ x, (Fintype.card {b : A // b ∉ T x} : ℝ) ≤
      Fintype.card A * Real.exp (-(1 : ℝ) / K) := by
    intro x
    have hAx : (Fintype.card A : ℝ) ≤ K * Fintype.card (T x) := by
      exact_mod_cast hd x
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hdiv : (Fintype.card A : ℝ) / K ≤ Fintype.card (T x) :=
      (div_le_iff₀ hK').mpr (by simpa only [mul_comm] using hAx)
    rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _)]
    calc
      _ ≤ Fintype.card A - (Fintype.card A : ℝ) / K := sub_le_sub_left hdiv _
      _ = (Fintype.card A : ℝ) * (-(1 : ℝ) / K + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)
  have ha : (0 : ℝ) < (Fintype.card A : ℝ) ^ k := by
    exact pow_pos (by exact_mod_cast Fintype.card_pos (α := A)) _
  have hle : (Fintype.card A : ℝ) ^ k ≤
      ∑ x : V, (Fintype.card {b : A // b ∉ T x} : ℝ) ^ k := by exact_mod_cast hc
  apply (not_lt_of_ge hle)
  calc
    _ ≤ ∑ _ : V, ((Fintype.card A : ℝ) * Real.exp (-(1 : ℝ) / K)) ^ k :=
      Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (hAK x) _
    _ = (Fintype.card A : ℝ) ^ k * ((Fintype.card V : ℝ) * Real.exp (-(k : ℝ) / K)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← Real.exp_nat_mul]
      rw [show (k : ℝ) * (-(1 : ℝ) / K) = -(k : ℝ) / K by ring]
      ring
    _ < _ := by simpa only [mul_one] using mul_lt_mul_of_pos_left hk ha

private lemma finite_cover_count {X : RelGraph} (v : X.V) (S : Set X.V) [Fintype S]
    (trans : ∀ x : X.V, ∃ e : Equiv.Perm X.V,
      RelGraph.IsIso (X := X) (Y := X) e ∧ e v = x)
    (K k : ℕ) (hK : 0 < K) (hS : Fintype.card X.V ≤ K * Fintype.card S)
    (hk : (Fintype.card X.V : ℝ) * Real.exp (-(k : ℝ) / K) < 1) :
    ∃ a : Fin k → Equiv.Perm X.V,
      (∀ j, RelGraph.IsIso (X := X) (Y := X) (a j)) ∧ ∀ x, ∃ j, a j x ∈ S := by
  classical
  let A := {e : Equiv.Perm X.V // RelGraph.IsIso (X := X) (Y := X) e}
  let T (x : X.V) : Set A := {e | e.1 x ∈ S}
  let instLocalAuto2 : Nonempty A := ⟨⟨Equiv.refl _, fun _ _ => Iff.rfl⟩⟩
  have equivT (x : X.V) : T x ≃ T v := by
    let e := (trans x).choose
    obtain ⟨he, hv⟩ := (trans x).choose_spec
    change RelGraph.IsIso (X := X) (Y := X) e at he
    change e v = x at hv
    exact
      { toFun := fun a => ⟨⟨e.trans a.1.1, fun y z =>
          (a.1.2 _ _).trans (he y z)⟩, by
            change a.1.1 (e v) ∈ S
            rw [hv]
            exact a.2⟩
        invFun := fun a => ⟨⟨e.symm.trans a.1.1, fun y z => by
          simpa using (a.1.2 (e.symm y) (e.symm z)).trans
            (he (e.symm y) (e.symm z)).symm⟩, by
              change a.1.1 (e.symm x) ∈ S
              rw [e.symm_apply_eq.mpr hv.symm]
              exact a.2⟩
        left_inv := fun a => by apply Subtype.ext; apply Subtype.ext; ext z; simp
        right_inv := fun a => by apply Subtype.ext; apply Subtype.ext; ext z; simp }
  let b : X.V × A ≃ A × X.V :=
    (Equiv.prodComm _ _).trans (Equiv.prodCongrRight fun a : A => a.1)
  let e : (Σ x : X.V, T x) ≃ A × S :=
    (Equiv.subtypeProdEquivSigmaSubtype (fun x (a : A) => a.1 x ∈ S)).symm.trans
      ((b.subtypeEquiv (q := fun p => p.2 ∈ S) (fun _ => Iff.rfl)).trans
        (((Equiv.prodComm A X.V).subtypeEquiv (q := fun p => p.1 ∈ S)
          (fun _ => Iff.rfl)).trans
            (Equiv.prodSubtypeFstEquivSubtypeProd.trans (Equiv.prodComm S A))))
  have hd := Fintype.card_congr e
  simp only [Fintype.card_sigma, Fintype.card_prod] at hd
  simp_rw [fun x => Fintype.card_congr (equivT x)] at hd
  have he : Fintype.card X.V * Fintype.card (T v) = Fintype.card A * Fintype.card S := by
    simpa using hd
  have hv : 0 < Fintype.card X.V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hdensity (x : X.V) : Fintype.card A ≤ K * Fintype.card (T x) := by
    rw [Fintype.card_congr (equivT x)]
    apply Nat.le_of_mul_le_mul_left _ hv
    calc
      _ ≤ (K * Fintype.card S) * Fintype.card A := Nat.mul_le_mul_right _ hS
      _ = _ := by
        calc
          (K * Fintype.card S) * Fintype.card A =
              K * (Fintype.card A * Fintype.card S) := by ring
          _ = _ := by rw [← he]; ring
  obtain ⟨a, ha⟩ := exists_hits T K k hK hdensity hk
  exact ⟨fun j => (a j).1, fun j => (a j).2, ha⟩

private lemma eval_cover_translates {f : RelGraph → ℝ} (hf : Spectral f) {X : RelGraph}
    (S : Set X.V) [Fintype S] {k : ℕ} (a : Fin k → Equiv.Perm X.V)
    (ha : ∀ j, RelGraph.IsIso (X := X) (Y := X) (a j))
    (hc : ∀ x, ∃ j, a j x ∈ S) :
    f X ≤ k * f (X.sub S) := by
  let h (x : X.V) : Σ _ : Fin k, S := ⟨(hc x).choose, ⟨_, (hc x).choose_spec⟩⟩
  calc
    _ ≤ ∑ _ : Fin k, f (X.sub S) := by
      apply cover_eval hf (fun _ : Fin k => X.sub S) h
      rintro x y ⟨he, hr⟩
      change (hc x).choose = (hc y).choose at he
      have h1 : X.rel (a (hc x).choose x) (a (hc y).choose y) := by
        have cast_id (i j : Fin k) (e : i = j) (v : S) :
            (Eq.rec (motive := fun _ _ => S) v e) = v := by cases e; rfl
        change X.rel (Eq.rec (motive := fun _ _ => S) (h x).2 he).1 (h y).2.1 at hr
        rw [cast_id] at hr
        exact hr
      rw [← he] at h1
      exact (ha _ _ _).mp h1
    _ = _ := by simp

private abbrev vertexFiber {X : RelGraph} {P : Type} (p : X.V → P) (j : P) : Set X.V :=
  {x | p x = j}

private abbrev fiberFintype {X : RelGraph} {P : Type} [DecidableEq P]
    (p : X.V → P) (j : P) : Fintype (vertexFiber p j) :=
  inferInstanceAs (Fintype {x : X.V // p x = j})

private lemma exists_large_fiber {X : RelGraph} (v : X.V) {P : Type} [Fintype P]
    [DecidableEq P] (p : X.V → P) :
    ∃ x : X.V, Fintype.card X.V ≤ Fintype.card P *
      @Fintype.card (vertexFiber p (p x)) (fiberFintype p (p x)) := by
  let C (i : P) := @Fintype.card (vertexFiber p i) (fiberFintype p i)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ C
    ⟨p v, Finset.mem_univ _⟩
  have he : Fintype.card X.V = ∑ j, C j := by
    let instLocalAuto3 : ∀ j : P, Fintype (vertexFiber p j) := fiberFintype p
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro j _
    exact Fintype.card_congr (Equiv.refl (vertexFiber p j))
  have h : Fintype.card X.V ≤ Fintype.card P * C i := by
    rw [he]
    calc
      _ ≤ ∑ _ : P, C i := Finset.sum_le_sum hi
      _ = _ := by simp
  have hc : 0 < C i := by
    by_contra! hn
    have hz : C i = 0 := Nat.eq_zero_of_le_zero hn
    have hp : 0 < Fintype.card X.V := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [hz, mul_zero] at h
    omega
  have hne : Nonempty (vertexFiber p i) := @Fintype.card_pos_iff _ (fiberFintype p i) |>.mp hc
  obtain ⟨⟨x,hx⟩⟩ := hne
  refine ⟨x, ?_⟩
  change p x = i at hx
  change Fintype.card X.V ≤ Fintype.card P * C (p x)
  rwa [hx]

private lemma eval_cover_fiber {X : RelGraph} (v : X.V) {P : Type} [Fintype P]
    [DecidableEq P] (p : X.V → P)
    (trans : ∀ x : X.V, ∃ e : Equiv.Perm X.V,
      RelGraph.IsIso (X := X) (Y := X) e ∧ e v = x)
    (K k : ℕ) (hK : 0 < K) (hP : Fintype.card P = K)
    (hk : (Fintype.card X.V : ℝ) * Real.exp (-(k : ℝ) / K) < 1) :
    ∃ x : X.V, ∀ (f : RelGraph → ℝ), Spectral f →
      f X ≤ k * f (@RelGraph.sub X (vertexFiber p (p x)) (fiberFintype p (p x))) := by
  obtain ⟨x, hx⟩ := exists_large_fiber (X := X) v p
  rw [hP] at hx
  let S := vertexFiber p (p x)
  let instLocalAuto4 : Fintype S := fiberFintype p (p x)
  obtain ⟨a, ha, hc⟩ := finite_cover_count (X := X) v S trans K k hK hx hk
  exact ⟨x, fun f hf => eval_cover_translates hf S a ha hc⟩

private lemma exp_cover_bound {N M n K : ℕ} (hN : N ≤ M ^ n) (hK : 0 < K) :
    (N : ℝ) * Real.exp (-((K * (n * M + 1) : ℕ) : ℝ) / K) < 1 := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hM : (M : ℝ) ≤ Real.exp M :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hpow : (N : ℝ) ≤ Real.exp ((n : ℝ) * M) := by
    rw [Real.exp_nat_mul]
    exact (by exact_mod_cast hN : (N : ℝ) ≤ (M : ℝ) ^ n).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hM _)
  push_cast
  rw [show -((K : ℝ) * ((n : ℝ) * M + 1)) / K = -((n : ℝ) * M + 1) by
    field_simp]
  calc
    _ ≤ Real.exp ((n : ℝ) * M) * Real.exp (-((n : ℝ) * M + 1)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    _ < 1 := by simp

open Filter Topology

private noncomputable def blend (t a b : ℝ) : ℝ := a ^ (1 - t) * b ^ t

private lemma blend_mono {t a b c d : ℝ} (ht : t ∈ Set.Icc 0 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    blend t a b ≤ blend t c d := by
  unfold blend
  exact mul_le_mul
    (Real.rpow_le_rpow ha hac (sub_nonneg.mpr ht.2))
    (Real.rpow_le_rpow hb hbd ht.1)
    (Real.rpow_nonneg hb _) (Real.rpow_nonneg (ha.trans hac) _)

private lemma blend_diag (t : ℝ) {a : ℝ} (ha : 0 < a) : blend t a a = a := by
  unfold blend
  rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]

private lemma blend_mul (t : ℝ) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    blend t (a * c) (b * d) = blend t a b * blend t c d := by
  unfold blend
  rw [Real.mul_rpow ha hc, Real.mul_rpow hb hd]
  ring

private noncomputable def sliceMax (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph) (n : ℕ) : ℝ :=
  ⨆ w : Fin n → X.V, blend t (f (wordClass X w)) (g (wordClass X w))

private lemma blend_le_sliceMax (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph)
    (n : ℕ) (w : Fin n → X.V) :
    blend t (f (wordClass X w)) (g (wordClass X w)) ≤ sliceMax f g t X n := by
  classical
  let F (w : Fin n → X.V) := blend t (f (wordClass X w)) (g (wordClass X w))
  exact le_ciSup (Set.finite_range F).bddAbove w

private lemma sliceMax_attains (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph) (n : ℕ)
    (w : Fin n → X.V) :
    ∃ z : Fin n → X.V, blend t (f (wordClass X z)) (g (wordClass X z)) =
      sliceMax f g t X n := by
  classical
  let instLocalAuto5 : Nonempty (Fin n → X.V) := ⟨w⟩
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ
    (fun z : Fin n → X.V => blend t (f (wordClass X z)) (g (wordClass X z)))
    Finset.univ_nonempty
  exact ⟨z, le_antisymm (blend_le_sliceMax f g t X n z)
    (ciSup_le fun u => hz u (Finset.mem_univ _))⟩

private lemma sliceMax_ge_one {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (n : ℕ) (w : Fin n → X.V) :
    1 ≤ sliceMax f g t X n := by
  rw [← blend_diag t zero_lt_one]
  exact (blend_mono ht zero_le_one zero_le_one
    (one_le_eval hf _ (wordClass_point w)) (one_le_eval hg _ (wordClass_point w))).trans
      (blend_le_sliceMax f g t X n w)

private lemma sliceMax_le_card_pow {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (n : ℕ) (w : Fin n → X.V) :
    sliceMax f g t X n ≤ (Fintype.card X.V : ℝ) ^ n := by
  obtain ⟨z, hz⟩ := sliceMax_attains f g t X n w
  have hsub (p : RelGraph → ℝ) (hp : Spectral p) :
      p (wordClass X z) ≤ (Fintype.card X.V : ℝ) ^ n := by
    have h := @subset_eval p hp (X.power (Fin n)) _ (wordClass X z).finite
    change p (wordClass X z) ≤ p (X.power (Fin n)) at h
    rw [power_eval hp] at h
    exact h.trans (pow_le_pow_left₀ (nonneg_eval hp X) (eval_le_card hp X) n)
  have hpos : (0 : ℝ) < (Fintype.card X.V : ℝ) ^ n :=
    zero_lt_one.trans_le ((one_le_eval hf _ (wordClass_point z)).trans (hsub f hf))
  rw [← hz, ← blend_diag t hpos]
  exact blend_mono ht (nonneg_eval hf _) (nonneg_eval hg _) (hsub f hf) (hsub g hg)

private lemma sliceMax_supermul {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (x : X.V) (m n : ℕ) :
    sliceMax f g t X m * sliceMax f g t X n ≤ sliceMax f g t X (m + n) := by
  obtain ⟨w, hw⟩ := sliceMax_attains f g t X m (fun _ => x)
  obtain ⟨z, hz⟩ := sliceMax_attains f g t X n (fun _ => x)
  let v := Sum.elim w z
  rw [← hw, ← hz, ← blend_mul t (nonneg_eval hf _) (nonneg_eval hg _)
    (nonneg_eval hf _) (nonneg_eval hg _)]
  calc
    _ ≤ blend t (f (wordClass X v)) (g (wordClass X v)) := blend_mono ht
      (mul_nonneg (nonneg_eval hf _) (nonneg_eval hf _))
      (mul_nonneg (nonneg_eval hg _) (nonneg_eval hg _))
      (wordClass_concat hf X w z) (wordClass_concat hg X w z)
    _ = blend t (f (wordClass X (v ∘ finSumFinEquiv.symm)))
        (g (wordClass X (v ∘ finSumFinEquiv.symm))) :=
      congrArg₂ (blend t) (wordClass_coordinates hf X finSumFinEquiv v)
        (wordClass_coordinates hg X finSumFinEquiv v)
    _ ≤ _ := blend_le_sliceMax f g t X _ _

private noncomputable def negRate (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph) (n : ℕ) : ℝ :=
  -(Real.log (sliceMax f g t X n)) / n

private lemma negRate_bdd {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (x : X.V) :
    BddBelow (Set.range (negRate f g t X)) := by
  refine ⟨-Real.log (Fintype.card X.V), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hC : (1 : ℝ) ≤ Fintype.card X.V := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨x⟩)
  by_cases hn : n = 0
  · simpa [negRate, hn] using Real.log_nonneg hC
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    apply (le_div_iff₀ hpos).mpr
    have h := Real.log_le_log (zero_lt_one.trans_le
      (sliceMax_ge_one hf hg ht X n (fun _ => x))) (sliceMax_le_card_pow hf hg ht X n
        (fun _ => x))
    rw [Real.log_pow] at h
    simpa [neg_mul, mul_comm] using neg_le_neg h

private noncomputable def logInterpolation (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph) : ℝ :=
  -sInf (negRate f g t X '' Set.Ici 1)

private noncomputable def interpolation (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph) : ℝ := by
  classical
  exact if Nonempty X.V then Real.exp (logInterpolation f g t X) else 0

private lemma interpolation_nonneg (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph) :
    0 ≤ interpolation f g t X := by
  unfold interpolation
  split <;> positivity

private lemma interpolation_eq_exp (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph) (x : X.V) :
    interpolation f g t X = Real.exp (logInterpolation f g t X) := by
  simp [interpolation, Nonempty.intro x]

private lemma sliceMax_le_interp_pow {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (x : X.V) {n : ℕ} (hn : 0 < n) :
    sliceMax f g t X n ≤ interpolation f g t X ^ n := by
  have h := csInf_le
    ((negRate_bdd hf hg ht X x).mono (Set.image_subset_range _ _))
    (⟨n, Nat.succ_le_of_lt hn, rfl⟩ : negRate f g t X n ∈ negRate f g t X '' Set.Ici 1)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs : (0 : ℝ) < sliceMax f g t X n :=
    zero_lt_one.trans_le (sliceMax_ge_one hf hg ht X n (fun _ => x))
  rw [interpolation_eq_exp f g t X x, ← Real.exp_nat_mul, ← Real.exp_log hs]
  apply Real.exp_le_exp.mpr
  have hh : sInf (negRate f g t X '' Set.Ici 1) * (n : ℝ) ≤
      -Real.log (sliceMax f g t X n) := (le_div_iff₀ hn').mp h
  simp only [logInterpolation]
  linarith [hh]

private lemma tendsto_sliceMax_root {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (x : X.V) :
    Tendsto (fun n : ℕ => Real.exp (Real.log (sliceMax f g t X n) / n)) atTop
      (𝓝 (interpolation f g t X)) := by
  let U (n : ℕ) := -Real.log (sliceMax f g t X n)
  have hu : Subadditive U := by
    intro m n
    have hm : (0 : ℝ) < sliceMax f g t X m :=
      zero_lt_one.trans_le (sliceMax_ge_one hf hg ht X m (fun _ => x))
    have hn : (0 : ℝ) < sliceMax f g t X n :=
      zero_lt_one.trans_le (sliceMax_ge_one hf hg ht X n (fun _ => x))
    have hh := Real.log_le_log (mul_pos hm hn) (sliceMax_supermul hf hg ht X x m n)
    rw [Real.log_mul hm.ne' hn.ne'] at hh
    dsimp [U]
    linarith
  have h := hu.tendsto_lim (negRate_bdd hf hg ht X x)
  rw [Subadditive.lim] at h
  change Tendsto (negRate f g t X) atTop (𝓝 (sInf (negRate f g t X '' Set.Ici 1))) at h
  rw [interpolation_eq_exp f g t X x]
  exact (Real.continuous_exp.tendsto _).comp (by
    simpa only [logInterpolation, negRate, neg_div, neg_neg] using h.neg)

private lemma interp_pow_le_sliceMax_of_lt {f g : RelGraph → ℝ} (hf : Spectral f)
    (hg : Spectral g) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (x : X.V)
    {a : ℝ} (ha : 0 < a) (hlt : a < interpolation f g t X) :
    ∀ᶠ n : ℕ in atTop, a ^ n ≤ sliceMax f g t X n := by
  have he := (tendsto_sliceMax_root hf hg ht X x).eventually (lt_mem_nhds hlt)
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hh := pow_le_pow_left₀ ha.le (le_of_lt hn) n
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn'.ne'),
    Real.exp_log (zero_lt_one.trans_le (sliceMax_ge_one hf hg ht X n (fun _ => x)))] at hh
  exact hh

private lemma power_comparison {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, a ^ n ≤ C * ((n : ℝ) + 1) ^ d * b ^ n) : a ≤ b := by
  by_contra! hlt
  have ha' := hb.trans_lt hlt
  have hr : b / a < 1 := (div_lt_one ha').mpr hlt
  have hr' := div_nonneg hb ha
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one d hr' hr).const_mul
    (max C 0 * (2 : ℝ) ^ d)
  have hl : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ max C 0 * (2 : ℝ) ^ d * ((n : ℝ) ^ d * (b / a) ^ n) := by
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn'
    have hn'' : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hh : (1 : ℝ) ≤ C * ((n : ℝ) + 1) ^ d * (b / a) ^ n := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha' _), one_mul]
      exact hn
    refine hh.trans ?_
    rw [← mul_assoc, mul_assoc (max C 0), ← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr' _)
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by positivity) (le_max_right _ _)
  have : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using ht) hl
  norm_num at this

private lemma interp_le_of_slices {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (x : X.V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n > 0, sliceMax f g t X n ≤ b ^ n) :
    interpolation f g t X ≤ b := by
  by_contra! hn
  obtain ⟨a, ha, hx⟩ := exists_between hn
  have ha' := hb.trans_lt ha
  have he := interp_pow_le_sliceMax_of_lt hf hg ht X x ha' hx
  have hl : a ≤ b := power_comparison ha'.le hb 0 (C := 1) (by
    filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn'
    simpa using hn.trans (h n hn'))
  exact ha.not_ge hl

private lemma interpolation_ge_one {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) (x : X.V) :
    1 ≤ interpolation f g t X := by
  have h := (sliceMax_ge_one hf hg ht X 1 (fun _ => x)).trans
    (sliceMax_le_interp_pow hf hg ht X x Nat.one_pos)
  simpa using h

private lemma interpolation_mono {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) {X Y : RelGraph} (h : X.V → Y.V)
    (hh : ∀ x y, Y.rel (h x) (h y) → X.rel x y) :
    interpolation f g t X ≤ interpolation f g t Y := by
  by_cases hx : Nonempty X.V
  · obtain ⟨x⟩ := hx
    apply interp_le_of_slices hf hg ht X x (interpolation_nonneg f g t Y)
    intro n hn
    obtain ⟨w, hw⟩ := sliceMax_attains f g t X n (fun _ => x)
    rw [← hw]
    exact (blend_mono ht (nonneg_eval hf _) (nonneg_eval hg _)
      (wordClass_mono hf h hh w) (wordClass_mono hg h hh w)).trans
      ((blend_le_sliceMax f g t Y n (h ∘ w)).trans
        (sliceMax_le_interp_pow hf hg ht Y (h x) hn))
  · simpa [interpolation, hx] using interpolation_nonneg f g t Y

private lemma eval_le_max_profile {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph)
    (x : X.V) (n : ℕ) :
    ∃ w : Fin n → X.V, f X ^ n ≤ ((n + 1 : ℕ) : ℝ) ^
      Fintype.card X.V * f (wordClass X w) := by
  classical
  let V := X.power (Fin n)
  let K := X.V → Fin (n + 1)
  let S (q : K) : Set V.V := {w | profile w = q}
  let G (q : K) := V.sub (S q)
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n → X.V)) (fun w => f (wordClass X w))
    (Finset.univ_nonempty_iff.mpr ⟨fun _ => x⟩)
  have hcover : f V ≤ ∑ q : K, f (G q) := by
    apply cover_eval hf G (fun w => ⟨profile w, ⟨w, rfl⟩⟩)
    rintro a b ⟨h, hr⟩
    have hcast {i j : K} (he : i = j) (u : S i) :
        (Eq.rec (motive := fun j _ => S j) u he).1 = u.1 := by
      cases he
      rfl
    change V.rel (Eq.rec (motive := fun j _ => S j) ⟨a, rfl⟩ h).1 b at hr
    rw [hcast] at hr
    exact hr
  refine ⟨w, ?_⟩
  calc
    _ = f V := (power_eval hf X n).symm
    _ ≤ _ := hcover
    _ ≤ ∑ _ : K, f (wordClass X w) := by
      apply Finset.sum_le_sum
      intro q _
      by_cases h : Nonempty (G q).V
      · obtain ⟨⟨z, hz⟩⟩ := h
        apply le_trans _ (hw z (Finset.mem_univ _))
        exact hf.mono ⟨fun a => ⟨a.1, profile_eq_iff.mp (a.2.trans hz.symm)⟩,
          fun _ _ hr => hr⟩
      · let instEmpty1 : IsEmpty (G q).V := not_nonempty_iff.mp h
        rw [empty_eval hf]
        exact nonneg_eval hf _
    _ = _ := by simp [K]

private lemma interp_eq_of_identical_slices {f g : RelGraph → ℝ}
    (hf : Spectral f) (hg : Spectral g) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph)
    (h : ∀ n (w : Fin n → X.V), blend t (f (wordClass X w)) (g (wordClass X w)) =
      f (wordClass X w)) :
    interpolation f g t X = f X := by
  classical
  by_cases hx : Nonempty X.V
  · obtain ⟨x⟩ := hx
    apply le_antisymm
    · apply interp_le_of_slices hf hg ht X x (nonneg_eval hf X)
      intro n _
      obtain ⟨w, hw⟩ := sliceMax_attains f g t X n (fun _ => x)
      rw [← hw, h, ← power_eval hf]
      exact @subset_eval f hf (X.power (Fin n)) _ (wordClass X w).finite
    · apply power_comparison (nonneg_eval hf X) (interpolation_nonneg f g t X)
        (Fintype.card X.V) (C := 1)
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      obtain ⟨w, hw⟩ := eval_le_max_profile hf X x n
      calc
        _ ≤ ((n : ℝ) + 1) ^ Fintype.card X.V * f (wordClass X w) := by simpa using hw
        _ ≤ _ := by
          rw [one_mul, ← h n w]
          exact mul_le_mul_of_nonneg_left
            ((blend_le_sliceMax f g t X n w).trans (sliceMax_le_interp_pow hf hg ht X x hn))
            (by positivity)
  · let instEmpty2 : IsEmpty X.V := not_nonempty_iff.mp hx
    rw [empty_eval hf]
    simp [interpolation, hx]

private lemma interpolation_zero {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    (X : RelGraph) : interpolation f g 0 X = f X := by
  apply interp_eq_of_identical_slices hf hg (by simp)
  intro n w
  simp [blend]

private lemma interpolation_swap (f g : RelGraph → ℝ) (t : ℝ) (X : RelGraph) :
    interpolation f g t X = interpolation g f (1 - t) X := by
  have h : ∀ n, sliceMax f g t X n = sliceMax g f (1 - t) X n := by
    intro n
    unfold sliceMax blend
    congr 1
    funext w
    rw [sub_sub_cancel, mul_comm]
  have he : negRate f g t X = negRate g f (1 - t) X := by
    funext n
    unfold negRate
    rw [h n]
  simp only [interpolation, logInterpolation, he]

private lemma interpolation_one {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    (X : RelGraph) : interpolation f g 1 X = g X := by
  rw [interpolation_swap, sub_self, interpolation_zero hg hf]

private lemma interpolation_discrete {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (k : ℕ) :
    interpolation f g t (RelGraph.discrete k) = k := by
  rw [← discrete_eval hf k]
  apply interp_eq_of_identical_slices hf hg ht
  intro n w
  let A := wordClass (RelGraph.discrete k) w
  have hi : RelGraph.IsIso (X := A) (Y := RelGraph.discrete (Fintype.card A.V))
      (Fintype.equivFin A.V) := by
    intro u v
    change (Fintype.equivFin A.V u = Fintype.equivFin A.V v) ↔ ∀ i, u.1 i = v.1 i
    rw [Equiv.apply_eq_iff_eq]
    exact ⟨fun h i => congrArg (fun z : A.V => z.1 i) h,
      fun h => Subtype.ext (funext h)⟩
  have he : f A = g A :=
    (le_of_iso hf _ hi).trans ((discrete_eval hf _).trans
      ((discrete_eval hg _).symm.trans (le_of_iso hg _ hi).symm))
  rw [← he]
  exact blend_diag t (zero_lt_one.trans_le (one_le_eval hf A (wordClass_point w)))

set_option maxHeartbeats 350000 in
-- Elaborating the profile fibers requires several dependent finite-type instances.
private lemma joint_cover (X Y : RelGraph) {n : ℕ} (w : Fin n → X.V) (z : Fin n → Y.V) :
    ∃ v : Fin n → (X.prod Y).V, ∀ (f : RelGraph → ℝ), Spectral f →
      f (wordClass X w) * f (wordClass Y z) ≤
        (((n + 1) ^ (Fintype.card X.V * Fintype.card Y.V) *
          (n * (Fintype.card X.V * Fintype.card Y.V) + 1) : ℕ) : ℝ) *
          f (wordClass (X.prod Y) v) := by
  classical
  let A := (wordClass X w).prod (wordClass Y z)
  let v₀ : A.V := (wordClass_point w, wordClass_point z)
  let word (u : A.V) : Fin n → X.V × Y.V := fun i => (u.1.1 i, u.2.1 i)
  let M := Fintype.card X.V * Fintype.card Y.V
  let K := (n + 1) ^ M
  let k := K * (n * M + 1)
  let P := (X.V × Y.V) → Fin (n + 1)
  let p (u : A.V) : P := profile (word u)
  have hk : 0 < K := pow_pos (Nat.succ_pos _) _
  have hP : Fintype.card P = K := by
    change Fintype.card ((X.V × Y.V) → Fin (n + 1)) = K
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
  have hA : @Fintype.card A.V (instFintypeVertex A) ≤ M ^ n := by
    have h := @Fintype.card_le_of_injective A.V (Fin n → X.V × Y.V)
      (instFintypeVertex A) (inferInstance) word (by
        intro a b he
        apply Prod.ext <;> apply Subtype.ext
        · exact funext (fun i => congrArg Prod.fst (congrFun he i))
        · exact funext (fun i => congrArg Prod.snd (congrFun he i)))
    have he : Fintype.card (Fin n → X.V × Y.V) = M ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact h.trans_eq he
  have htrans (v : A.V) : ∃ e : Equiv.Perm A.V,
      RelGraph.IsIso (X := A) (Y := A) e ∧ e v₀ = v := by
    obtain ⟨e, he, hv⟩ := wordClass_transitive X w v₀.1 v.1
    obtain ⟨d, hd, hw⟩ := wordClass_transitive Y z v₀.2 v.2
    exact ⟨Equiv.prodCongr e d, fun _ _ => and_congr (he _ _) (hd _ _), Prod.ext hv hw⟩
  obtain ⟨u, hu⟩ := eval_cover_fiber (X := A) v₀ p htrans K k hk hP
    (exp_cover_bound (n := n) hA hk)
  refine ⟨word u, fun f hf => ?_⟩
  let B := @RelGraph.sub A (vertexFiber p (p u)) (fiberFintype p (p u))
  have hsub : f B ≤ f (wordClass (X.prod Y) (word u)) :=
    hf.mono ⟨fun v => ⟨word v.1, profile_eq_iff.mp v.2⟩, fun _ _ h => ⟨
      fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [← hf.mul]
  exact (hu f hf).trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k))

private lemma interpolation_mul {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X Y : RelGraph) :
    interpolation f g t (X.prod Y) = interpolation f g t X * interpolation f g t Y := by
  classical
  by_cases hx : Nonempty X.V
  · by_cases hy : Nonempty Y.V
    · obtain ⟨x⟩ := hx
      obtain ⟨y⟩ := hy
      let P := X.prod Y
      let a := interpolation f g t X
      let b := interpolation f g t Y
      let c := interpolation f g t P
      have ha := interpolation_nonneg f g t X
      have hb := interpolation_nonneg f g t Y
      have hc := interpolation_nonneg f g t P
      apply le_antisymm
      · apply interp_le_of_slices hf hg ht P (x,y) (mul_nonneg ha hb)
        intro n hn
        obtain ⟨w, hw⟩ := sliceMax_attains f g t P n (fun _ => (x,y))
        rw [← hw, mul_pow]
        calc
          _ ≤ blend t (f (wordClass X (Prod.fst ∘ w)) * f (wordClass Y (Prod.snd ∘ w)))
              (g (wordClass X (Prod.fst ∘ w)) * g (wordClass Y (Prod.snd ∘ w))) :=
            blend_mono ht (nonneg_eval hf _) (nonneg_eval hg _)
              (wordClass_product_le hf X Y w) (wordClass_product_le hg X Y w)
          _ = _ := blend_mul t (nonneg_eval hf _) (nonneg_eval hg _)
            (nonneg_eval hf _) (nonneg_eval hg _)
          _ ≤ _ := mul_le_mul
            ((blend_le_sliceMax f g t X n _).trans (sliceMax_le_interp_pow hf hg ht X x hn))
            ((blend_le_sliceMax f g t Y n _).trans (sliceMax_le_interp_pow hf hg ht Y y hn))
            (mul_nonneg (Real.rpow_nonneg (nonneg_eval hf _) _)
              (Real.rpow_nonneg (nonneg_eval hg _) _))
            (pow_nonneg ha _)
      · change a * b ≤ c
        by_contra! hn
        have hb' : 0 < b := zero_lt_one.trans_le (interpolation_ge_one hf hg ht Y y)
        obtain ⟨d, hd, hda⟩ := exists_between ((div_lt_iff₀ hb').mpr hn)
        have hd' : 0 < d := (div_nonneg hc hb).trans_lt hd
        have hdb : c < b * d := by simpa only [mul_comm b d] using (div_lt_iff₀ hb').mp hd
        obtain ⟨e, he, heb⟩ := exists_between ((div_lt_iff₀ hd').mpr hdb)
        have he' : 0 < e := (div_nonneg hc hd'.le).trans_lt he
        have hlim := (div_lt_iff₀ hd').mp he
        apply hlim.not_ge
        rw [mul_comm]
        let M := Fintype.card X.V * Fintype.card Y.V
        apply power_comparison (mul_nonneg hd'.le he'.le) hc (M + 1) (C := (M : ℝ) + 1)
        filter_upwards [interp_pow_le_sliceMax_of_lt hf hg ht X x hd' hda,
          interp_pow_le_sliceMax_of_lt hf hg ht Y y he' heb, eventually_gt_atTop (0 : ℕ)]
          with n hdn hen hnn
        obtain ⟨w, hw⟩ := sliceMax_attains f g t X n (fun _ => x)
        obtain ⟨z, hz⟩ := sliceMax_attains f g t Y n (fun _ => y)
        obtain ⟨v, hv⟩ := joint_cover X Y w z
        let k := (n + 1) ^ M * (n * M + 1)
        have hk : 0 < k := mul_pos (pow_pos (Nat.succ_pos _) _) (Nat.succ_pos _)
        calc
          _ = d ^ n * e ^ n := mul_pow _ _ _
          _ ≤ sliceMax f g t X n * sliceMax f g t Y n :=
            mul_le_mul hdn hen (pow_nonneg he'.le _) (zero_le_one.trans
              (sliceMax_ge_one hf hg ht X n (fun _ => x)))
          _ ≤ (k : ℝ) * blend t (f (wordClass P v)) (g (wordClass P v)) := by
            rw [← hw, ← hz, ← blend_mul t (nonneg_eval hf _) (nonneg_eval hg _)
              (nonneg_eval hf _) (nonneg_eval hg _)]
            rw [← blend_diag t (Nat.cast_pos.mpr hk), ← blend_mul t
              (Nat.cast_nonneg _) (Nat.cast_nonneg _) (nonneg_eval hf _) (nonneg_eval hg _)]
            exact blend_mono ht (mul_nonneg (nonneg_eval hf _) (nonneg_eval hf _))
              (mul_nonneg (nonneg_eval hg _) (nonneg_eval hg _)) (hv f hf) (hv g hg)
          _ ≤ (k : ℝ) * c ^ n := mul_le_mul_of_nonneg_left
            ((blend_le_sliceMax f g t P n v).trans (sliceMax_le_interp_pow hf hg ht P (x,y) hnn))
            (Nat.cast_nonneg _)
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc _)
            dsimp [k]
            push_cast
            rw [pow_succ, ← mul_assoc, mul_comm ((M : ℝ) + 1)]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    · have hp : ¬ Nonempty (X.prod Y).V := fun ⟨p⟩ => hy ⟨p.2⟩
      simp [interpolation, hp, hy]
  · have hp : ¬ Nonempty (X.prod Y).V := fun ⟨p⟩ => hx ⟨p.1⟩
    simp [interpolation, hp, hx]

/-- The coordinates taking letters from the left summand. -/
private def leftPattern {I U V : Type} [Fintype I] (w : I → U ⊕ V) : Finset I :=
  Finset.univ.filter fun i => (w i).isLeft

private lemma mem_leftPattern {I U V : Type} [Fintype I] {w : I → U ⊕ V} {i : I} :
    i ∈ leftPattern w ↔ (w i).isLeft := by simp [leftPattern]

private noncomputable def joinParts {I U V : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (u : s → U) (v : (sᶜ : Finset I) → V) (i : I) : U ⊕ V :=
  if h : i ∈ s then .inl (u ⟨i,h⟩) else .inr (v ⟨i, Finset.mem_compl.mpr h⟩)

private lemma pattern_join {I U V : Type} [Fintype I] [DecidableEq I] (s : Finset I)
    (u : s → U) (v : (sᶜ : Finset I) → V) :
    leftPattern (joinParts s u v) = s := by
  ext i
  rw [mem_leftPattern]
  by_cases h : i ∈ s <;> simp [joinParts, h]

private def leftPart {I U V : Type} [Fintype I] {s : Finset I}
    (w : I → U ⊕ V) (h : leftPattern w = s) (i : s) : U :=
  Equiv.sumIsLeft ⟨w i, mem_leftPattern.mp (h.symm ▸ i.2)⟩

private lemma isRight_of_not_left {U V : Type} {z : U ⊕ V} (h : ¬ z.isLeft) :
    z.isRight := by
  cases z <;> simp_all

private def rightPart {I U V : Type} [Fintype I] [DecidableEq I] {s : Finset I}
    (w : I → U ⊕ V) (h : leftPattern w = s) (i : (sᶜ : Finset I)) : V :=
  Equiv.sumIsRight ⟨w i, isRight_of_not_left (fun he => by
    have hi : (i : I) ∈ leftPattern w := mem_leftPattern.mpr he
    rw [h] at hi
    exact Finset.mem_compl.mp i.2 hi)⟩

private lemma inl_leftPart {I U V : Type} [Fintype I] {s : Finset I}
    (w : I → U ⊕ V) (h : leftPattern w = s) (i : s) :
    Sum.inl (leftPart w h i) = w i :=
  congrArg Subtype.val (Equiv.sumIsLeft.symm_apply_apply ⟨w i, _⟩)

private lemma inr_rightPart {I U V : Type} [Fintype I] [DecidableEq I] {s : Finset I}
    (w : I → U ⊕ V) (h : leftPattern w = s) (i : (sᶜ : Finset I)) :
    Sum.inr (rightPart w h i) = w i :=
  congrArg Subtype.val (Equiv.sumIsRight.symm_apply_apply ⟨w i, _⟩)

private lemma part_histograms {I U V : Type} [Fintype I] [DecidableEq I] {s : Finset I}
    {w z : I → U ⊕ V} (hw : leftPattern w = s) (hz : leftPattern z = s)
    (h : histogram w = histogram z) :
    histogram (leftPart w hw) = histogram (leftPart z hz) ∧
      histogram (rightPart w hw) = histogram (rightPart z hz) := by
  obtain ⟨e, he⟩ := equiv_of_histogram h
  have hm (i : I) : i ∈ s ↔ e i ∈ s := by
    have ha : i ∈ s ↔ (w i).isLeft := by rw [← hw, mem_leftPattern]
    have hb : e i ∈ s ↔ (w i).isLeft := by rw [← hz, mem_leftPattern, he]
    exact ha.trans hb.symm
  constructor
  · apply histogram_equiv (e.subtypeEquiv hm)
    intro i
    apply Sum.inl.inj (β := V)
    exact (inl_leftPart z hz _).trans ((he i).trans (inl_leftPart w hw i).symm)
  · apply histogram_equiv (e.subtypeEquiv fun i => by simpa using not_congr (hm i))
    intro i
    apply Sum.inr.inj (α := U)
    exact (inr_rightPart z hz _).trans ((he i).trans (inr_rightPart w hw i).symm)

private lemma pattern_congr {I U V : Type} [Fintype I] {w z : I → U ⊕ V}
    (e : Equiv.Perm I) (h : ∀ i, w (e i) = z i) :
    ∀ i, i ∈ leftPattern z ↔ e i ∈ leftPattern w := by
  intro i
  rw [mem_leftPattern, mem_leftPattern, h]

private lemma compatible_same_pattern {I : Type} [Fintype I] (X Y : RelGraph)
    {w z : I → (X.sum Y).V} (h : ∀ i, (X.sum Y).rel (w i) (z i)) :
    leftPattern w = leftPattern z := by
  ext i
  rw [mem_leftPattern, mem_leftPattern]
  specialize h i
  cases hw : w i <;> cases hz : z i <;> simp_all

private noncomputable abbrev patternFiber {I : Type} [Fintype I]
    (X Y : RelGraph) (w : I → (X.sum Y).V) (s : Finset I) : RelGraph := by
  classical
  exact (wordClass (X.sum Y) w).sub {u | leftPattern u.1 = s}

private lemma pattern_fiber_sum {f : RelGraph → ℝ} (hf : Spectral f)
    {I : Type} [Fintype I] (X Y : RelGraph) (w : I → (X.sum Y).V) :
    f (wordClass (X.sum Y) w) ≤ ∑ s : Finset I, f (patternFiber X Y w s) := by
  classical
  apply cover_eval hf (patternFiber X Y w)
    (fun u : (wordClass (X.sum Y) w).V => ⟨leftPattern u.1, ⟨u, rfl⟩⟩)
  rintro a b ⟨h, hr⟩
  let A := wordClass (X.sum Y) w
  let P (s : Finset I) := (patternFiber X Y w s).V
  have hcast {s t : Finset I} (he : s = t) (z : P s) :
      (Eq.rec (motive := fun q _ => P q) z he).1 = z.1 := by cases he; rfl
  change A.rel (Eq.rec (motive := fun q _ => P q) ⟨a, rfl⟩ h).1 b at hr
  rw [hcast] at hr
  exact hr

private lemma pattern_fiber_le {f : RelGraph → ℝ} (hf : Spectral f)
    {I : Type} [Fintype I] [DecidableEq I] (X Y : RelGraph)
    (w : I → (X.sum Y).V) (s : Finset I) (v : (patternFiber X Y w s).V) :
    f (patternFiber X Y w s) ≤ f (wordClass X (leftPart w rfl)) *
      f (wordClass Y (rightPart w rfl)) := by
  rw [← hf.mul]
  let A := patternFiber X Y w s
  let B := wordClass X (leftPart w rfl)
  let C := wordClass Y (rightPart w rfl)
  obtain ⟨e, he⟩ := equiv_of_histogram v.1.2.symm
  change ∀ i, v.1.1 (e i) = w i at he
  let transform (u : A.V) : I → (X.sum Y).V := u.1.1 ∘ e
  have hpat (u : A.V) : leftPattern (transform u) = leftPattern w := by
    ext i
    rw [mem_leftPattern]
    change (u.1.1 (e i)).isLeft ↔ i ∈ leftPattern w
    rw [← mem_leftPattern, u.2, ← v.2]
    exact (pattern_congr e he i).symm
  have hhist (u : A.V) : histogram (transform u) = histogram w :=
    (histogram_equiv (u := transform u) (v := u.1.1) e (fun _ => rfl)).trans u.1.2
  have hpart (u : A.V) := part_histograms (hpat u) rfl (hhist u)
  let map (u : A.V) : (B.prod C).V :=
    (⟨leftPart (transform u) (hpat u), (hpart u).1⟩,
      ⟨rightPart (transform u) (hpat u), (hpart u).2⟩)
  apply hf.mono
  refine ⟨map, fun a b h i => ?_⟩
  let j := e.symm i
  have hrel : (X.sum Y).rel (transform a j) (transform b j) := by
    by_cases hj : j ∈ leftPattern w
    · let q : leftPattern w := ⟨j,hj⟩
      rw [← inl_leftPart (transform a) (hpat a) q, ← inl_leftPart (transform b) (hpat b) q]
      exact h.1 q
    · let q : ((leftPattern w)ᶜ : Finset I) := ⟨j, Finset.mem_compl.mpr hj⟩
      rw [← inr_rightPart (transform a) (hpat a) q, ← inr_rightPart (transform b) (hpat b) q]
      exact h.2 q
  change (X.sum Y).rel (a.1.1 (e (e.symm i))) (b.1.1 (e (e.symm i))) at hrel
  rwa [Equiv.apply_symm_apply] at hrel

private lemma blend_wordClass_le {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X : RelGraph) {I : Type} [Fintype I] (w : I → X.V) :
    blend t (f (wordClass X w)) (g (wordClass X w)) ≤
      interpolation f g t X ^ Fintype.card I := by
  classical
  let n := Fintype.card I
  let e := Fintype.equivFin I
  let z := w ∘ e.symm
  rw [wordClass_coordinates hf X e w, wordClass_coordinates hg X e w]
  by_cases hn : n = 0
  · have h : ∀ (f : RelGraph → ℝ), Spectral f → f (wordClass X z) ≤ 1 := by
      intro f hf
      have hsub := @subset_eval f hf (X.power (Fin n)) _ (wordClass X z).finite
      change f (wordClass X z) ≤ f (X.power (Fin n)) at hsub
      rwa [power_eval hf, hn, pow_zero] at hsub
    change _ ≤ interpolation f g t X ^ n
    rw [hn, pow_zero, ← blend_diag t zero_lt_one]
    exact blend_mono ht (nonneg_eval hf _) (nonneg_eval hg _) (h f hf) (h g hg)
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    exact (blend_le_sliceMax f g t X n z).trans
      (sliceMax_le_interp_pow hf hg ht X (z ⟨0,hpos⟩) hpos)

private lemma interpolation_add_upper {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X Y : RelGraph) :
    interpolation f g t (X.sum Y) ≤ interpolation f g t X + interpolation f g t Y := by
  classical
  let Z := X.sum Y
  let a := interpolation f g t X
  let b := interpolation f g t Y
  have ha := interpolation_nonneg f g t X
  have hb := interpolation_nonneg f g t Y
  by_cases hZ : Nonempty Z.V
  · obtain ⟨z⟩ := hZ
    apply interp_le_of_slices hf hg ht Z z (add_nonneg ha hb)
    intro n _
    obtain ⟨w, hw⟩ := sliceMax_attains f g t Z n (fun _ => z)
    let p := leftPattern w
    let L := wordClass X (leftPart w rfl)
    let R := wordClass Y (rightPart w rfl)
    let J := {s : Finset (Fin n) // Nonempty (patternFiber X Y w s).V}
    let k := Fintype.card J
    have hJ : Nonempty J := ⟨⟨p, ⟨⟨wordClass_point w, rfl⟩⟩⟩⟩
    have hk : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos_iff.mpr hJ
    have hfib (f : RelGraph → ℝ) (hf : Spectral f) :
        f (wordClass Z w) ≤ k * (f L * f R) := by
      refine (pattern_fiber_sum hf X Y w).trans ?_
      calc
        _ ≤ ∑ s : Finset (Fin n), if Nonempty (patternFiber X Y w s).V then
            f L * f R else 0 := by
          apply Finset.sum_le_sum
          intro s _
          split
          · rename_i h
            exact pattern_fiber_le hf X Y w s h.some
          · rename_i h
            let instLocalAuto6 : IsEmpty (patternFiber X Y w s).V := not_nonempty_iff.mp h
            exact (empty_eval hf _).le
        _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [← Fintype.card_subtype]
    have hsCard (s : J) : s.1.card = p.card := by
      let u : (patternFiber X Y w s).V := s.2.some
      obtain ⟨e, he⟩ := equiv_of_histogram u.1.2
      have hh : ∀ i, i ∈ s.1 ↔ e i ∈ p := by
        intro i
        rw [← u.2]
        exact pattern_congr e he i
      simpa using Fintype.card_congr (e.subtypeEquiv hh)
    rw [← hw]
    calc
      _ ≤ blend t (k * (f L * f R)) (k * (g L * g R)) :=
        blend_mono ht (nonneg_eval hf _) (nonneg_eval hg _) (hfib f hf) (hfib g hg)
      _ = k * (blend t (f L) (g L) * blend t (f R) (g R)) := by
        rw [blend_mul t hk.le hk.le (mul_nonneg (nonneg_eval hf _) (nonneg_eval hf _))
          (mul_nonneg (nonneg_eval hg _) (nonneg_eval hg _)), blend_diag t hk,
          blend_mul t (nonneg_eval hf _) (nonneg_eval hg _) (nonneg_eval hf _) (nonneg_eval hg _)]
      _ ≤ k * (a ^ p.card * b ^ (n - p.card)) := by
        apply mul_le_mul_of_nonneg_left _ hk.le
        have hL := blend_wordClass_le hf hg ht X (leftPart w rfl)
        have hR := blend_wordClass_le hf hg ht Y (rightPart w rfl)
        rw [Fintype.card_coe] at hL hR
        rw [Finset.card_compl, Fintype.card_fin] at hR
        exact mul_le_mul hL hR
          (mul_nonneg (Real.rpow_nonneg (nonneg_eval hf _) _)
            (Real.rpow_nonneg (nonneg_eval hg _) _)) (pow_nonneg ha _)
      _ = ∑ s : J, a ^ s.1.card * b ^ (n - s.1.card) := by
        simp only [hsCard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, k]
      _ ≤ ∑ s : Finset (Fin n), a ^ s.card * b ^ (n - s.card) := by
        let W (s : Finset (Fin n)) := a ^ s.card * b ^ (n - s.card)
        let H := Finset.univ.filter (fun s => Nonempty (patternFiber X Y w s).V)
        have he : (∑ s : J, W s.1) = ∑ s ∈ H, W s :=
          (Finset.sum_subtype H (fun s => by simp [H]) W).symm
        change (∑ s : J, W s.1) ≤ ∑ s, W s
        rw [he]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _))
      _ = _ := by simpa using Fintype.sum_pow_mul_eq_add_pow (Fin n) a b
  · change interpolation f g t Z ≤ a + b
    unfold interpolation
    split
    · contradiction
    · exact add_nonneg (interpolation_nonneg f g t X) (interpolation_nonneg f g t Y)

private lemma iso_eq_of_mono {F : RelGraph → ℝ}
    (hm : ∀ {X Y : RelGraph} (h : X.V → Y.V),
      (∀ x y, Y.rel (h x) (h y) → X.rel x y) → F X ≤ F Y)
    {X Y : RelGraph} (e : X.V ≃ Y.V) (he : RelGraph.IsIso e) : F X = F Y := by
  apply le_antisymm (hm e fun x y => (he x y).mp)
  exact hm e.symm fun x y h => by simpa using (he (e.symm x) (e.symm y)).mpr h

set_option maxHeartbeats 350000 in
-- The word map uses two finite coordinate types that depend on the chosen summand pattern.
private lemma union_power_comparison {F : RelGraph → ℝ}
    (hmono : ∀ {X Y : RelGraph} (h : X.V → Y.V),
      (∀ x y, Y.rel (h x) (h y) → X.rel x y) → F X ≤ F Y)
    (hmul : ∀ X Y, F (X.prod Y) = F X * F Y)
    (hdisc : ∀ k, F (RelGraph.discrete k) = k)
    (X Y : RelGraph) (n : ℕ) :
    (F X + F Y) ^ n ≤ ((n : ℝ) + 1) * F (X.sum Y) ^ n := by
  classical
  let p (s : Finset (Fin n)) : Fin (n + 1) :=
    ⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩
  let A (k : Fin (n + 1)) := {s : Finset (Fin n) // p s = k}
  let m (k : Fin (n + 1)) := Fintype.card (A k)
  have hPow := power_eval_of (fun {_ _} e => iso_eq_of_mono hmono e) hmul
    (by simpa using hdisc 1)
  have h (k : Fin (n + 1)) :
      (m k : ℝ) * (F X ^ k.1 * F Y ^ (n - k.1)) ≤ F (X.sum Y) ^ n := by
    let G := (RelGraph.discrete (m k)).prod
      ((X.power (Fin k.1)).prod (Y.power (Fin (n - k.1))))
    let s (j : Fin (m k)) := (Fintype.equivFin (A k)).symm j
    have hs (j : Fin (m k)) : (s j).1.card = k.1 := congrArg Fin.val (s j).2
    let e (j : Fin (m k)) : (s j).1 ≃ Fin k.1 :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin, hs])
    let d (j : Fin (m k)) : (((s j).1)ᶜ : Finset (Fin n)) ≃ Fin (n - k.1) :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hs])
    let map (u : G.V) : Fin n → (X.sum Y).V :=
      joinParts (s u.1).1 (u.2.1 ∘ e u.1) (u.2.2 ∘ d u.1)
    have hrel (u v : G.V) (hr : (∀ i, (X.sum Y).rel (map u i) (map v i))) : G.rel u v := by
      obtain ⟨i,a,b⟩ := u
      obtain ⟨j,c,d'⟩ := v
      have hp := compatible_same_pattern X Y hr
      change leftPattern (joinParts (s i).1 (a ∘ e i) (b ∘ d i)) =
        leftPattern (joinParts (s j).1 (c ∘ e j) (d' ∘ d j)) at hp
      rw [pattern_join, pattern_join] at hp
      have hij : i = j := (Fintype.equivFin (A k)).symm.injective (Subtype.ext hp)
      subst j
      refine ⟨rfl, ⟨fun l => ?_, fun l => ?_⟩⟩
      · let q := (e i).symm l
        have hh := hr q.1
        change (X.sum Y).rel (joinParts (s i).1 (a ∘ e i) (b ∘ d i) q.1)
          (joinParts (s i).1 (c ∘ e i) (d' ∘ d i) q.1) at hh
        have hq : q.1 ∈ (s i).1 := q.2
        simp only [joinParts, dite_eq_left hq, Function.comp_apply] at hh
        change X.rel (a ((e i) ((e i).symm l))) (c ((e i) ((e i).symm l))) at hh
        rwa [Equiv.apply_symm_apply] at hh
      · let q := (d i).symm l
        have hh := hr q.1
        change (X.sum Y).rel (joinParts (s i).1 (a ∘ e i) (b ∘ d i) q.1)
          (joinParts (s i).1 (c ∘ e i) (d' ∘ d i) q.1) at hh
        have hq : q.1 ∉ (s i).1 := Finset.mem_compl.mp q.2
        simp only [joinParts, dite_eq_right hq, Function.comp_apply] at hh
        change Y.rel (b ((d i) ((d i).symm l))) (d' ((d i) ((d i).symm l))) at hh
        rwa [Equiv.apply_symm_apply] at hh
    have H := hmono (X := G) (Y := (X.sum Y).power (Fin n)) map hrel
    dsimp only [G] at H
    rw [hmul, hdisc, hmul, hPow, hPow, hPow] at H
    exact H
  have hsum : (∑ s : Finset (Fin n), F X ^ s.card * F Y ^ (n - s.card)) =
      ∑ k : Fin (n + 1), (m k : ℝ) * (F X ^ k.1 * F Y ^ (n - k.1)) := by
    let E := (Equiv.sigmaFiberEquiv p).symm
    calc
      _ = ∑ q : Σ k, A k, F X ^ q.1.1 * F Y ^ (n - q.1.1) :=
        Fintype.sum_equiv E _ _ (fun _ => rfl)
      _ = _ := by simp [Fintype.sum_sigma, m]
  calc
    _ = ∑ s : Finset (Fin n), F X ^ s.card * F Y ^ (n - s.card) := by
      simpa using (Fintype.sum_pow_mul_eq_add_pow (Fin n) (F X) (F Y)).symm
    _ = _ := hsum
    _ ≤ ∑ _ : Fin (n + 1), F (X.sum Y) ^ n := Finset.sum_le_sum fun k _ => h k
    _ = _ := by simp

private lemma interpolation_add_lower {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (X Y : RelGraph) :
    interpolation f g t X + interpolation f g t Y ≤ interpolation f g t (X.sum Y) := by
  apply power_comparison (add_nonneg (interpolation_nonneg f g t X) (interpolation_nonneg f g t Y))
    (interpolation_nonneg f g t _) 1 (C := 1)
  apply Filter.Eventually.of_forall
  intro n
  simpa only [one_mul, pow_one] using union_power_comparison
    (fun h hh => interpolation_mono hf hg ht h hh) (interpolation_mul hf hg ht)
    (interpolation_discrete hf hg ht) X Y n

private lemma interpolation_spectral {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : Spectral (interpolation f g t) where
  mono := fun ⟨h, hh⟩ => interpolation_mono hf hg ht h hh
  add X Y := le_antisymm (interpolation_add_upper hf hg ht X Y)
    (interpolation_add_lower hf hg ht X Y)
  mul := interpolation_mul hf hg ht
  one := by simpa using interpolation_discrete hf hg ht 1

private lemma log_blend {t a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (blend t a b) = (1 - t) * Real.log a + t * Real.log b := by
  unfold blend
  rw [Real.log_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne',
    Real.log_rpow ha, Real.log_rpow hb]

private lemma log_slice_bound {f : RelGraph → ℝ} (hf : Spectral f) (X : RelGraph)
    (n : ℕ) (w : Fin n → X.V) :
    0 ≤ Real.log (f (wordClass X w)) ∧
      Real.log (f (wordClass X w)) ≤ (n : ℝ) * Real.log (Fintype.card X.V) := by
  have h := one_le_eval hf _ (wordClass_point w)
  have hs : f (wordClass X w) ≤ f (X.power (Fin n)) :=
    @subset_eval f hf (X.power (Fin n)) _ (wordClass X w).finite
  rw [power_eval hf] at hs
  have hb := hs.trans (pow_le_pow_left₀ (nonneg_eval hf X) (eval_le_card hf X) n)
  exact ⟨Real.log_nonneg h,
    (Real.log_le_log (zero_lt_one.trans_le h) hb).trans_eq (Real.log_pow _ _)⟩

private lemma negRate_step {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    (X : RelGraph) (x : X.V) {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    negRate f g s X n - Real.log (Fintype.card X.V) * |t - s| ≤ negRate f g t X n := by
  obtain ⟨w, hw⟩ := sliceMax_attains f g t X n (fun _ => x)
  have ha := zero_lt_one.trans_le (one_le_eval hf _ (wordClass_point w))
  have hb := zero_lt_one.trans_le (one_le_eval hg _ (wordClass_point w))
  have hpos : (0 : ℝ) < blend s (f (wordClass X w)) (g (wordClass X w)) :=
    mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hl := Real.log_le_log hpos (blend_le_sliceMax f g s X n w)
  have hfa := log_slice_bound hf X n w
  have hfb := log_slice_bound hg X n w
  have hmono : (t - s) * (Real.log (g (wordClass X w)) - Real.log (f (wordClass X w))) ≤
      |t - s| * ((n : ℝ) * Real.log (Fintype.card X.V)) := by
    calc
      _ ≤ |(t - s) * (Real.log (g (wordClass X w)) - Real.log (f (wordClass X w)))| :=
        le_abs_self _
      _ = _ * |Real.log (g (wordClass X w)) - Real.log (f (wordClass X w))| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold negRate
  rw [← hw, log_blend ha hb]
  rw [log_blend ha hb] at hl
  have he : -Real.log (sliceMax f g s X n) -
      Real.log (Fintype.card X.V) * |t - s| * (n : ℝ) ≤
      -((1 - t) * Real.log (f (wordClass X w)) + t * Real.log (g (wordClass X w))) := by
    nlinarith only [hmono, hl]
  have hd := (div_le_div_iff_of_pos_right hn').mpr he
  rwa [sub_div, mul_div_cancel_right₀ _ hn'.ne'] at hd

private lemma logInterpolation_step {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    (X : RelGraph) (x : X.V) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) :
    logInterpolation f g t X - logInterpolation f g s X ≤
      Real.log (Fintype.card X.V) * |t - s| := by
  have h : sInf (negRate f g s X '' Set.Ici 1) -
      Real.log (Fintype.card X.V) * |t - s| ≤ sInf (negRate f g t X '' Set.Ici 1) := by
    refine le_csInf ⟨_, ⟨1, by simp, rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    exact (sub_le_sub_right (csInf_le
      ((negRate_bdd hf hg hs X x).mono (Set.image_subset_range _ _))
      (⟨n, hn, rfl⟩ : negRate f g s X n ∈ negRate f g s X '' Set.Ici 1)) _).trans
      (negRate_step hf hg X x (Set.mem_Ici.mp hn) s t)
  unfold logInterpolation
  linarith

private lemma interpolation_continuousOn {f g : RelGraph → ℝ} (hf : Spectral f) (hg : Spectral g)
    (X : RelGraph) : ContinuousOn (fun t => interpolation f g t X) (Set.Icc 0 1) := by
  classical
  by_cases hX : Nonempty X.V
  · obtain ⟨x⟩ := hX
    simp only [interpolation_eq_exp f g _ X x]
    apply Real.continuous_exp.comp_continuousOn
    let K := (Real.log (Fintype.card X.V)).toNNReal
    refine (LipschitzOnWith.of_dist_le_mul (K := K) ?_).continuousOn
    intro s hs t ht
    have hcard : (1 : ℝ) ≤ Fintype.card X.V := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (Nonempty.intro x))
    have hlog := Real.log_nonneg hcard
    dsimp only [K]
    rw [Real.coe_toNNReal _ hlog, Real.dist_eq, Real.dist_eq, abs_le]
    have h1 := logInterpolation_step hf hg X x hs (t := t)
    have h2 := logInterpolation_step hf hg X x ht (t := s)
    rw [abs_sub_comm t s] at h1
    exact ⟨by linarith, h2⟩
  · simpa [interpolation, hX] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Icc 0 1))

/--
Resolved true: Vrana showed that every spectral point admits a probabilistic refinement, so that the
asymptotic spectrum can be parameterized by a convex set (abstract); Wigderson and Zuiddam record
that "the asymptotic spectrum of graphs is known to be connected [Vra21]" and that connectivity and
even log-convexity of the spectrum was proved by Vrana. Source: A. Schrijver (with S. Polak),
abstract on the asymptotic spectrum of graphs and the Shannon capacity, in Combinatorial
Optimization, Oberwolfach Reports 15 (2018), no. 50, p. 3005, DOI 10.4171/OWR/2018/50; resolution:
P. Vrana, Probabilistic refinement of the asymptotic spectrum of graphs, Combinatorica 41 (2021),
DOI 10.1007/s00493-020-4324-5, arXiv:1903.01857; A. Wigderson and J. Zuiddam, Asymptotic spectra:
theory, applications and extensions, Bull. Amer. Math. Soc. (2026), DOI 10.1090/bull/1880, Vrana,
abstract: the asymptotic spectrum can be parameterized with a convex set; Wigderson-Zuiddam: 'the
asymptotic spectrum of graphs is known to be connected [Vra21]' and 'connectivity and even
log-convexity of the spectrum was proved (by Vrana [Vra21])', https://arxiv.org/abs/1903.01857.
-/
public theorem asymptoticSpectrumConnected_holds : asymptoticSpectrumConnected
 := by
  refine ⟨spectrum_nonempty, isPreconnected_of_forall_pair ?_⟩
  intro f hf g hg
  let ff := liftPoint f
  let gg := liftPoint g
  let F (t : ℝ) (G : FinGraph) := interpolation ff gg t (RelGraph.ofFin G)
  have hff : Spectral ff := spectral_lift hf
  have hgg : Spectral gg := spectral_lift hg
  have hcont : ContinuousOn F (Set.Icc 0 1) :=
    continuousOn_pi.mpr fun G => interpolation_continuousOn hff hgg (RelGraph.ofFin G)
  have hzero : F 0 = f := funext fun G =>
    (interpolation_zero hff hgg _).trans (lift_ofFin hf G)
  have hone : F 1 = g := funext fun G =>
    (interpolation_one hff hgg _).trans (lift_ofFin hg G)
  refine ⟨F '' Set.Icc 0 1, ?_, ⟨0, by simp, hzero⟩, ⟨1, by simp, hone⟩,
    ((isConnected_Icc zero_le_one).image F hcont).isPreconnected⟩
  rintro _ ⟨t, ht, rfl⟩
  exact of_spectral (interpolation_spectral hff hgg ht)

end MathlibExt.GraphTheory.AsymptoticSpectrumGraphsConnectedOWR16633Problem008Wanted
