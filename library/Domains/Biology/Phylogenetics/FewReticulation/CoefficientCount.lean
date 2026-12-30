/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PositionLabellings

/-!
# Vertex-labelled coefficients from weighted shapes

Forgetting the labels leaves a size-graded decoration and a bijective assignment of vertex
positions. Summing the canonical assignments recovers the coefficient multiplied by the factorial
of the vertex count.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalGrade
open NormalPruning NormalCoreCensus NormalForestCensus NormalSeries NormalDecorSeries
open NormalFamilySeries NormalTreeLabels NormalShape

variable {M : Type} {k : ℕ}

/-- Put the varying decoration type back into the payload sum. -/
def piece : (c : Option (Core M)) → SlotDecor c → Packed Unit M
  | none, d => .inl d
  | some t, d => .inr ⟨t,d⟩

/-- Separate the core index from the varying type of its decorations. -/
def components : Tree Unit M ≃ Σ c : Option (Core M),SlotDecor c :=
  pruneEquiv.trans
    { toFun := fun | .inl p => ⟨none,p⟩ | .inr ⟨t,d⟩ => ⟨some t,d⟩
      invFun := fun ⟨c,d⟩ => piece c d
      left_inv := by rintro (t | ⟨c,d⟩) <;> rfl
      right_inv := by rintro ⟨(_ | c),d⟩ <;> rfl }

/-- A prescribed core family and a choice of its unlabelled plane decorations. -/
abbrev GradedShape (k : ℕ) := Σ f : Forest k, (j : Slot k) → SlotDecor (f j)

/-- The unlabelled forest obtained from those decorations. -/
def assemble (s : GradedShape k) : Shape k := fun j => unpack (piece (s.1 j) (s.2 j))

/-- Splitting and assembling all slots is a bijection on unlabelled shapes as well. -/
def shapeEquiv : Shape k ≃ GradedShape k where
  toFun s := ⟨fun j => (components (s j)).1, fun j => (components (s j)).2⟩
  invFun := assemble
  left_inv s := by funext j; exact components.symm_apply_apply (s j)
  right_inv := by
    rintro ⟨c,d⟩
    let join (a : Slot k → Σ t : Option (Core (Mark k)),SlotDecor t) : GradedShape k :=
      ⟨fun j => (a j).1, fun j => (a j).2⟩
    have eq : (fun j => components (assemble ⟨c,d⟩ j)) = (fun j => ⟨c j,d j⟩) := by
      funext j
      exact components.apply_symm_apply ⟨c j,d j⟩
    exact congrArg join eq

/-- The assembled shape has the prescribed cores. -/
theorem cores_assemble (s : GradedShape k) : cores (assemble s) = s.1 := by
  funext j
  have e := (pruneEquiv (V := Unit) (M := Mark k)).apply_symm_apply (piece (s.1 j) (s.2 j))
  change project (pack (unpack (piece (s.1 j) (s.2 j)))) = _
  rw [show pack (unpack (piece (s.1 j) (s.2 j))) = _ from e]
  have proj (c : Option (Core (Mark k))) (d : SlotDecor c) : project (piece c d) = c := by
    cases c <;> rfl
  exact proj _ _

private theorem expanded (p : Plain Unit) : size (p.expand : Tree Unit M) = plainSize p ∧
    (1/2 : ℝ)^NormalTreeLabels.forks (p.expand : Tree Unit M) = plainWeight p := by
  induction p with
  | leaf => simp [Plain.expand,size,NormalTreeLabels.forks,plainSize,plainWeight]
  | fork v l r hl hr =>
    simp only [Plain.expand,size,NormalTreeLabels.forks,plainSize,plainWeight,pow_add,pow_one,
      hl.1,hr.1,hl.2,hr.2,and_self]

private theorem chain_stats (s : List (Step Unit)) (t : Tree Unit M) :
    size (chain s t) = chains.size s + size t ∧
    (1/2 : ℝ)^NormalTreeLabels.forks (chain s t) = chains.wt s * (1/2 :
      ℝ)^NormalTreeLabels.forks t := by
  induction s with
  | nil => simp [chain,chains,lists]
  | cons step s ih =>
    rcases step with ⟨v,b,p⟩
    have sz : chains.size ((v,b,p)::s) = 1 + plainSize p + chains.size s := by
      change 1 + (0 + plainSize p) + _ = _; rw [Nat.zero_add]; rfl
    have wt : chains.wt ((v,b,p)::s) = 1/2 * plainWeight p * chains.wt s := by
      change 1/2 * (1 * plainWeight p) * _ = _; rw [one_mul]; rfl
    cases b <;> simp only [chain,size,NormalTreeLabels.forks,sz,wt,pow_add,pow_one,ih.1,ih.2,
      (expanded (M := M) p).1,(expanded (M := M) p).2] <;> constructor <;> ring

private theorem decor_stats (t : Core M) (d : Decor Unit t) :
    size (inflate t d) = (decorClass t).size d ∧
    (1/2 : ℝ)^NormalTreeLabels.forks (inflate t d) = (decorClass t).wt d := by
  induction t with
  | tip i =>
    rcases d with ⟨s,v,p⟩
    rw [inflate]
    rw [(chain_stats s _).1,(chain_stats s _).2]
    change _ + (1 + _) = _ + (1 + plainSize p) ∧ _ * (1/2 : ℝ)^(NormalTreeLabels.forks
      p.expand) = _ * (1 * plainWeight p)
    rw [(expanded (M := M) p).1,(expanded (M := M) p).2,one_mul]; exact ⟨rfl,rfl⟩
  | mark i c ih =>
    rcases d with ⟨s,v,dc⟩
    rw [inflate,(chain_stats s _).1,(chain_stats s _).2]
    change _ + (1 + size (inflate c dc)) = _ + (1 + (decorClass c).size dc) ∧
      _ * (1/2 : ℝ)^(NormalTreeLabels.forks (inflate c dc)) = _ * (1 * (decorClass c).wt dc)
    rw [(ih dc).1,(ih dc).2,one_mul]; exact ⟨rfl,rfl⟩
  | fork l r hl hr =>
    rcases d with ⟨s,v,dl,dr⟩
    rw [inflate,(chain_stats s _).1,(chain_stats s _).2]
    change _ + (1 + (size (inflate l dl) + size (inflate r dr))) = _ + (1 + ((decorClass
      l).size dl + (decorClass r).size dr)) ∧
      _ * (1/2 : ℝ)^(1+(NormalTreeLabels.forks (inflate l dl) + NormalTreeLabels.forks (inflate
        r dr))) = _ * (1/2 * ((decorClass l).wt dl * (decorClass r).wt dr))
    simp only [pow_add,pow_one,(hl dl).1,(hr dr).1,(hl dl).2,(hr dr).2,and_self]

private theorem slot_stats (c : Option (Core M)) (d : SlotDecor c) :
    size (unpack (piece c d)) = (slotClass c).size d ∧
    (1/2 : ℝ)^NormalTreeLabels.forks (unpack (piece c d)) = (slotClass c).wt d := by
  cases c with
  | none => exact expanded d
  | some t => exact decor_stats t d

/-- The enumerated degree and weight of a concrete decoration are its actual vertex count
and its independent child-pair labelling weight, including the anchor positions. -/
theorem degree_weight (f : Forest k) (d : ∀ j, SlotDecor (f j)) :
    (ensemble f).size d = k + ∑ j, size (assemble ⟨f,d⟩ j) ∧
    (ensemble f).wt d = (1/2 : ℝ)^(∑ j, NormalTreeLabels.forks (assemble ⟨f,d⟩ j)) := by
  obtain ⟨sz,wt⟩ := (slotProduct_laws (fun j => slotClass (f j))).2 d
  change k + (slotProduct (fun j => slotClass (f j))).size d = _ ∧ 1 * (slotProduct (fun j =>
    slotClass (f j))).wt d = _
  rw [sz,wt,one_mul,← Finset.prod_pow_eq_pow_sum]
  exact ⟨congrArg (k+·) (Finset.sum_congr rfl fun j _ => (slot_stats (f j) (d j)).1.symm),
    Finset.prod_congr rfl fun j _ => (slot_stats (f j) (d j)).2.symm⟩

end NormalGrade

namespace NormalLabelledCensus
open NormalPruning NormalCoreCensus NormalForestCensus NormalSeries NormalKernel NormalDecorSeries
open NormalFamilySeries NormalTreeLabels NormalShape NormalGrade NormalLayout NormalExtraction
open NormalOrderedLabels PowerSeries

variable {k n : ℕ}

private instance placesFintype (s : Shape k) : Fintype (Places s) := by
  let pf (j : Slot k) := posFintype (s j)
  exact inferInstanceAs (Fintype (Fin k ⊕ Σ j, Pos (s j)))

private instance bifFintype (s : Shape k) : Fintype (Bif s) := by
  let pf (j : Slot k) := forkFintype (s j)
  exact inferInstanceAs (Fintype (Σ j, Fork (s j)))

/-- The anchor and tree positions account for all vertices of the shape. -/
theorem place_card (s : Shape k) : Nat.card (Places s) = k + ∑ j, size (s j) := by
  let pf (j : Slot k) := posFintype (s j)
  change Nat.card (Fin k ⊕ Σ j, Pos (s j)) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  simp_rw [(position_cards _).1]

private theorem bif_card (s : Shape k) : Nat.card (Bif s) = ∑ j, NormalTreeLabels.forks (s j) := by
  let ff (j : Slot k) := forkFintype (s j)
  change Nat.card (Σ j, Fork (s j)) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [(position_cards _).2]

/-- Finite indexing type of all admissible plane cores and all their size-`n` decorations. -/
abbrev Key (k n : ℕ) := Σ c : ↥(allCores k), ↥((ensemble c.val).atSize n)

/-- Forget the finite-fibre membership proofs of a shape key. -/
def keyData (q : Key k n) : GradedShape k := ⟨q.1.1,q.2.1⟩

/-- Forgetting the membership proofs is injective. -/
theorem key_inj : Function.Injective (@keyData k n) := by
  rintro ⟨⟨f,hf⟩,⟨d,hd⟩⟩ ⟨⟨g,hg⟩,⟨e,he⟩⟩ eq
  change (Sigma.mk f d : GradedShape k) = ⟨g,e⟩ at eq
  obtain ⟨rfl,eq'⟩ := Sigma.mk.inj_iff.mp eq
  obtain rfl := eq_of_heq eq'
  rfl

/-- A bijective position assignment satisfying the disjoint fork inequalities. -/
abbrev Canon (s : Shape k) (n : ℕ) := {lab : Places s ≃ Fin n // Ordered (slots s) lab}

private theorem key_places (q : Key k n) : Nat.card (Places (assemble (keyData q))) = n := by
  rw [place_card, keyData, ← (degree_weight q.1.1 q.2.1).1]
  exact Class.mem.mp q.2.2

private theorem canon_card (q : Key k n) :
    (Nat.card (Canon (assemble (keyData q)) n) : ℝ) = (n.factorial : ℝ) * (ensemble q.1.1).wt
      q.2.1 := by
  let s := assemble (keyData q)
  have hn : Fintype.card (Places s) = n := by rw [← Nat.card_eq_fintype_card]; exact key_places q
  have h := ordered_card (slots s) (Fintype.equivFinOfCardEq hn)
  rw [key_places q,bif_card] at h
  rw [(degree_weight q.1.1 q.2.1).2,one_div,inv_pow,← div_eq_mul_inv]
  apply (eq_div_iff (by positivity : (2 : ℝ)^(∑ j, NormalTreeLabels.forks (s j)) ≠ 0)).mpr
  exact_mod_cast h

/-- Unique splitting of a labelled layout into its finite core, its unlabelled decoration,
and a sorted bijection onto the labels. -/
noncomputable def coefficientEquiv (k n : ℕ) :
    (Σ q : Key k n, Canon (assemble (keyData q)) n) ≃
      {p : Payload (Fin n) k // Layout p ∧ CoreDAG p ∧ Separated p} := by
  let build (x : Σ q : Key k n, Canon (assemble (keyData q)) n) :=
    labelled (assemble (keyData x.1)) x.2.1.toFun
  have valid (x) : Layout (build x) ∧ CoreDAG (build x) ∧ Separated (build x) := by
    apply labelled_iff.mpr
    refine ⟨x.2.1.bijective,x.2.2,?_⟩
    rw [cores_assemble]
    exact mem_allCores.mp x.1.1.2
  refine Equiv.ofBijective (fun x => ⟨build x,valid x⟩) ⟨?_,?_⟩
  · rintro ⟨q,⟨e,he⟩⟩ ⟨r,⟨g,hg⟩⟩ eq
    have raw := forestLabelEquiv.injective (show forestLabelEquiv ⟨assemble (keyData q),e.toFun⟩ =
      forestLabelEquiv ⟨assemble (keyData r),g.toFun⟩ from congrArg Subtype.val eq)
    obtain ⟨shapes, maps⟩ := Sigma.mk.inj_iff.mp raw
    have same : q = r := key_inj (shapeEquiv.symm.injective shapes)
    subst r
    have eg : e = g := Equiv.ext (congrFun (eq_of_heq maps))
    subst g; rfl
  · rintro ⟨p,hp⟩
    obtain ⟨⟨s,F⟩,eq⟩ := forestLabelEquiv.surjective p
    obtain ⟨⟨f,d⟩,rfl⟩ := shapeEquiv.symm.surjective s
    change labelled (assemble ⟨f,d⟩) F = p at eq
    subst p
    obtain ⟨bij,ord,ok⟩ := labelled_iff.mp hp
    rw [cores_assemble] at ok
    let e := Equiv.ofBijective F bij
    have sz : (ensemble f).size d = n := by
      rw [(degree_weight f d).1,← place_card (assemble ⟨f,d⟩)]
      exact (Nat.card_congr e).trans (Nat.card_fin n)
    let q : Key k n := ⟨⟨f,mem_allCores.mpr ok⟩,⟨d,Class.mem.mpr sz⟩⟩
    exact ⟨⟨q,⟨e,ord⟩⟩,rfl⟩

/-- The size-`n` coefficient is the actual labelled layout count divided by `n!`. -/
theorem coefficient_formula (k n : ℕ) :
    (Nat.card {p : Payload (Fin n) k // Layout p ∧ CoreDAG p ∧ Separated p} : ℝ) =
      n.factorial * ((∑ f ∈ allCores k, series (ensemble f)).coeff n) := by
  classical
  rw [Nat.card_congr (coefficientEquiv k n).symm,Nat.card_sigma,Nat.cast_sum]
  simp_rw [canon_card]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_sigma,map_sum]
  simp only [series, coeff_mk,Finset.sum_coe_sort]
  exact Finset.sum_coe_sort (allCores k) (fun f => ∑ a ∈ (ensemble f).atSize n, (ensemble f).wt a)

end NormalLabelledCensus

namespace NormalReduction

open NormalForest NormalKernel
open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts

/-- The decoration coefficient identity: the labelled admissible forests are counted by decorating
reduced forests, with `weights[b-1]` reduced forests having `b` split vertices. -/
def Decorations (k : ℕ) (weights : List ℕ) : Prop :=
  ∀ n : ℕ, (Nat.card {c : Code (Fin n) k // c.Feasible} : ℝ) =
    n.factorial * (k.factorial * (2 : ℝ) ^ k) * (total k 1 weights).coeff n

/-- Once the forest decorations are counted, the analytic sum is the one for normal networks. -/
theorem transfer {k : ℕ} {w : List ℕ} {z v : ℝ} (h : Decorations k w)
    (hs : Sums z (total k 1 w) v) :
    HasSum (fun n : ℕ => (vertexLabelledNormalCount k n : ℝ) * z ^ n / n.factorial) v := by
  apply hs.congr_fun
  intro n
  have hn := h n
  rw [card_feasible] at hn
  push_cast at hn
  have d : (k.factorial : ℝ) * 2 ^ k ≠ 0 := by positivity
  have e : (vertexLabelledNormalCount k n : ℝ) = n.factorial * (total k 1 w).coeff n := by
    apply mul_right_cancel₀ d
    convert hn using 1
    ring
  rw [e]
  field_simp


end NormalReduction

namespace NormalCensus
open NormalExtraction NormalForest NormalLayout NormalKernel NormalReduction

/-- For positive `k`, enumerating the independent layouts of the acyclic, separated cores is
necessary and sufficient for the remaining coefficient identity. -/
theorem decorations_iff_payload {k : ℕ} (hk : 0 < k) {weights : List ℕ} :
    Decorations k weights ↔ ∀ n : ℕ,
      (Nat.card {p : Payload (Fin n) k // Layout p ∧ CoreDAG p ∧ Separated p} : ℝ) =
        n.factorial * (k.factorial * (2 : ℝ) ^ k) * (total k 1 weights).coeff n := by
  have same (n : ℕ) : Nat.card {p : Payload (Fin n) k // Layout p ∧ CoreDAG p ∧ Separated p} =
      Nat.card {c : Code (Fin n) k // c.Feasible} := by
    let e : {p : Payload (Fin n) k // Admissible p} ≃ {p // Layout p ∧ CoreDAG p ∧ Separated p} :=
      Equiv.subtypeEquivProp (funext fun _ => propext (admissible_iff_of_pos hk))
    exact Nat.card_congr (e.symm.trans decorationEquiv.symm)
  simp only [Decorations, same]


end NormalCensus

end Domains.Biology.Phylogenetics.FewReticulation
