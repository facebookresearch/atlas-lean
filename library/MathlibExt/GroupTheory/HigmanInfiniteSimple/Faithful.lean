/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Codes
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Semantics
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Presentation
import Mathlib.Tactic.Group

/-!
# The finite presentation of Thompson's group `V` is faithful

Let `g` be six elements of a group `G` satisfying the relation families of the infinite
presentation (`ThompsonV.Gens.Families`). For an ordered complete prefix code `L`, listing the
leaves of a tree `R` in the order `σ`, put `codePhi L = Phi0 g R * S σ`. For an element `f` of
Thompson's group `V` and a tree `T` on whose leaf cones `f` acts by prefix replacement,
`ThompsonV.psi f = codePhi (f T) * (Phi0 g T)⁻¹`, where `f T` lists the images of the leaves of
`T`; it does not depend on `T`. Splitting a leaf multiplies both factors on the right by the
same element `E`, and reordering a code multiplies `codePhi` by `S` of the reordering
(naturality, `ThompsonV.Gens.naturality`).

For each generator `s` of the model, with corresponding element `w` of `G`,
`psi (s * f) = w * psi f`. Applied to the presented group `ThompsonV.Pres`, this shows that
`psi (toModel w) = w`, so `ThompsonV.toModel` is injective; and `toModel (psi f) = f` for
`f ∈ V`, so its image is `V`. Hence `ThompsonV.Pres ≃* V` (`ThompsonV.presEquivV`).
-/

@[expose] public section

namespace ThompsonV

open Cantor PrefixTree

variable {G : Type*} [Group G] {g : Gens G} (hg : g.Families)

/-! ### Ordered codes -/

private theorem Orders.mem_iff {L : List (List Bool)} {R : PrefixTree} {σ : Equiv.Perm (Fin R.size)}
    (h : Orders L R σ) {v : List Bool} : v ∈ L ↔ v ∈ R.leaves := by
  rw [h, List.mem_ofFn]
  constructor
  · rintro ⟨p, rfl⟩
    exact List.getElem_mem _
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    refine ⟨σ⁻¹ ⟨j, by rwa [← length_leaves]⟩, ?_⟩
    simp [PrefixTree.addr]

open Classical in
/- The element attached to an ordered complete prefix code: if `L` lists the leaves of `R` in
the order `σ`, it is `Phi0 g R * S σ`. -/
noncomputable def codePhi (L : List (List Bool)) : G :=
  if h : ∃ R : PrefixTree, ∃ σ : Equiv.Perm (Fin R.size), Orders L R σ then
    Phi0 g h.choose * g.S hg h.choose.size h.choose_spec.choose
  else 1

theorem codePhi_eq {L : List (List Bool)} {R : PrefixTree} {σ : Equiv.Perm (Fin R.size)}
    (h : Orders L R σ) : codePhi hg L = Phi0 g R * g.S hg R.size σ := by
  have key : ∀ (R' : PrefixTree) (σ' : Equiv.Perm (Fin R'.size)), Orders L R' σ' →
      Phi0 g R' * g.S hg R'.size σ' = Phi0 g R * g.S hg R.size σ := by
    intro R' σ' h'
    obtain ⟨rfl, hσ⟩ := h'.unique h
    rw [eq_of_heq hσ]
  have hex : ∃ R : PrefixTree, ∃ σ : Equiv.Perm (Fin R.size), Orders L R σ := ⟨R, σ, h⟩
  unfold codePhi
  split_ifs
  exact key _ _ hex.choose_spec.choose_spec

private theorem S_permCongr {a b : ℕ} (h : a = b) (τ : Equiv.Perm (Fin a)) :
    g.S hg b (Equiv.permCongr (finCongr h) τ) = g.S hg a τ := by
  subst h
  congr 1

/- Splitting the `p`-th word of an ordered code multiplies `codePhi` by `E` on the right. -/
theorem codePhi_splitAt {L : List (List Bool)} {R : PrefixTree} {σ : Equiv.Perm (Fin R.size)}
    (h : Orders L R σ) (p : ℕ) (hp : p < R.size) :
    codePhi hg (splitAt L p) = codePhi hg L * g.E R.size p := by
  have h' := h.split ⟨p, hp⟩
  rw [codePhi_eq hg h', codePhi_eq hg h, S_permCongr, Phi0_split hg.F R _ (σ _).2, mul_assoc,
    Gens.naturality, ← mul_assoc]

/-! ### The map `psi` -/

/- `codePhi` of the images of the leaves of `T` under `f`, times `(Phi0 g T)⁻¹`. -/
noncomputable def psiAt (f : Equiv.Perm Cantor) (T : PrefixTree) : G :=
  codePhi hg (T.leaves.map (img f)) * (Phi0 g T)⁻¹

private theorem orders_image {f : Equiv.Perm Cantor} {T : PrefixTree} (hf : Fine f T) :
    ∃ R : PrefixTree, ∃ σ : Equiv.Perm (Fin R.size),
      Orders (T.leaves.map (img f)) R σ ∧ T.size = R.size := by
  obtain ⟨R, σ, hR⟩ := (isCode_image hf).exists_orders
  exact ⟨R, σ, hR, by rw [← hR.length_eq, List.length_map, length_leaves]⟩

private theorem psiAt_split {f : Equiv.Perm Cantor} {T : PrefixTree} (hf : Fine f T) {i : ℕ}
    (hi : i < T.size) : psiAt hg f (T.split i) = psiAt hg f T := by
  obtain ⟨R, σ, hR, hlen⟩ := orders_image hf
  unfold psiAt
  rw [image_split hf hi, codePhi_splitAt hg hR i (hlen ▸ hi), Phi0_split hg.F T i hi, hlen]
  group

private theorem psiAt_of_splitReach {f : Equiv.Perm Cantor} {T U : PrefixTree} (hf : Fine f T)
    (h : SplitReach T U) : psiAt hg f U = psiAt hg f T := by
  induction h with
  | refl => rfl
  | step h i hi ih => rw [psiAt_split hg (hf.of_splitReach h) hi, ih]

private theorem psiAt_eq {f : Equiv.Perm Cantor} {T T' : PrefixTree} (hT : Fine f T)
    (hT' : Fine f T') :
    psiAt hg f T = psiAt hg f T' := by
  rw [← psiAt_of_splitReach hg hT (SplitReach.of_refines (join_refines_left T T')),
    ← psiAt_of_splitReach hg hT' (SplitReach.of_refines (join_refines_right T T'))]

open Classical in
/- The map from the model of Thompson's group `V` to `G`: `psiAt f T` for any tree `T` on
whose leaf cones `f` acts by prefix replacement. -/
noncomputable def psi (f : Equiv.Perm Cantor) : G :=
  if h : ∃ n, Uniform f n then psiAt hg f (PrefixTree.full h.choose) else 1

theorem psi_eq {f : Equiv.Perm Cantor} {T : PrefixTree} (hf : f ∈ V) (hT : Fine f T) :
    psi hg f = psiAt hg f T := by
  have hf' : ∃ n, Uniform f n := hf
  unfold psi
  split_ifs
  exact psiAt_eq hg (fine_full hf'.choose_spec) hT

theorem psi_one : psi hg (1 : Equiv.Perm Cantor) = 1 := by
  have h1 : Fine (⇑(1 : Equiv.Perm Cantor)) leaf := fun w _ => ⟨w, fun _ => rfl⟩
  rw [psi_eq hg V.one_mem h1, psiAt]
  have h1' : img (⇑(1 : Equiv.Perm Cantor)) [] = [] := img_eq fun _ => rfl
  have : leaf.leaves.map (img ⇑(1 : Equiv.Perm Cantor)) = leaf.leaves := by
    simp only [leaves_leaf, List.map_cons, List.map_nil, h1']
  rw [this, codePhi_eq hg (orders_leaves leaf), map_one, Phi0_leaf]
  simp

/-! ### Multiplying by a generator -/

/-- If `codePhi (s D) = w * Phi0 g D` for one tree `D` on which `s` acts by prefix replacement,
then the same holds for every such tree. -/
private theorem codePhi_map_tree {s : Equiv.Perm Cantor} {w : G} {D : PrefixTree} (hD : Fine s D)
    (hbase : codePhi hg (D.leaves.map (img s)) = w * Phi0 g D) {R : PrefixTree} (hR : Fine s R) :
    codePhi hg (R.leaves.map (img s)) = w * Phi0 g R := by
  have step : ∀ U : PrefixTree, Fine s U → ∀ i, i < U.size →
      (codePhi hg ((U.split i).leaves.map (img s)) = w * Phi0 g (U.split i) ↔
        codePhi hg (U.leaves.map (img s)) = w * Phi0 g U) := by
    intro U hU i hi
    obtain ⟨R', σ, hR', hlen⟩ := orders_image hU
    rw [image_split hU hi, codePhi_splitAt hg hR' i (hlen ▸ hi), Phi0_split hg.F U i hi, hlen,
      ← mul_assoc]
    exact mul_left_inj _
  have up : ∀ U, SplitReach D U → codePhi hg (U.leaves.map (img s)) = w * Phi0 g U := by
    intro U h
    induction h with
    | refl => exact hbase
    | step h i hi ih => exact (step _ (hD.of_splitReach h) i hi).mpr ih
  have down : ∀ U, SplitReach R U → codePhi hg (U.leaves.map (img s)) = w * Phi0 g U →
      codePhi hg (R.leaves.map (img s)) = w * Phi0 g R := by
    intro U h
    induction h with
    | refl => exact id
    | step h i hi ih => exact fun hU => ih ((step _ (hR.of_splitReach h) i hi).mp hU)
  exact down _ (SplitReach.of_refines (join_refines_left R D))
    (up _ (SplitReach.of_refines (join_refines_right R D)))

private theorem getD_map_img {s : Cantor → Cantor} {R : PrefixTree} (j : Fin R.size) :
    (R.leaves.map (img s)).getD j [] = img s (R.addr j) := by
  have hj : (j : ℕ) < R.leaves.length := by rw [length_leaves]; exact j.2
  rw [← PrefixTree.getD_leaves]
  simp [List.getD_eq_getElem?_getD]

private theorem img_leaf_eq {s : Equiv.Perm Cantor} {R R' : PrefixTree}
    {ρ : Equiv.Perm (Fin R'.size)}
    (h : Orders (R.leaves.map (img s)) R' ρ) (hlen : R.size = R'.size) (j : Fin R.size) :
    img s (R.addr j) = R'.addr (ρ (Fin.cast hlen j)) := by
  rw [← getD_map_img, ← h.getD_eq (Fin.cast hlen j)]
  rfl

/-- If `s` acts by prefix replacement on the words of an ordered code `L`, then
`codePhi (s L) = w * codePhi L`, given the base case of `codePhi_map_tree`. -/
private theorem codePhi_map {s : Equiv.Perm Cantor} {w : G} {D : PrefixTree} (hD : Fine s D)
    (hbase : codePhi hg (D.leaves.map (img s)) = w * Phi0 g D) {L : List (List Bool)}
    {R : PrefixTree} {σ : Equiv.Perm (Fin R.size)} (h : Orders L R σ) (hs : Fine s R) :
    codePhi hg (L.map (img s)) = w * codePhi hg L := by
  obtain ⟨R', ρ, hR', hlen⟩ := orders_image hs
  have hord : Orders (L.map (img s)) R' (ρ * Equiv.permCongr (finCongr hlen) σ) := by
    unfold Orders
    rw [h, List.map_ofFn, List.ofFn_congr hlen]
    congr 1
    funext q
    simp only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.permCongr_apply, finCongr_apply,
      finCongr_symm]
    rw [img_leaf_eq hR' hlen]
  rw [codePhi_eq hg hord, map_mul, S_permCongr, ← mul_assoc, ← codePhi_eq hg hR',
    codePhi_map_tree hg hD hbase hs, codePhi_eq hg h, mul_assoc]

/-- **Multiplying by a generator.** If `s ∈ V` acts by prefix replacement on the leaf cones of a
tree `D` with `codePhi (s D) = w * Phi0 g D`, then `psi (s * f) = w * psi f` for every `f ∈ V`. -/
private theorem psi_mul_of_base {s : Equiv.Perm Cantor} (hs : s ∈ V) {w : G} {D : PrefixTree}
    (hD : Fine s D)
    (hbase : codePhi hg (D.leaves.map (img s)) = w * Phi0 g D) {f : Equiv.Perm Cantor}
    (hf : f ∈ V) : psi hg (s * f) = w * psi hg f := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := V.mul_mem hs ⟨n, hn⟩
  have hfT : Fine f (join (full n) (full m)) := (fine_full hn).of_refines (join_refines_left _ _)
  have hsfT : Fine ⇑(s * f) (join (full n) (full m)) :=
    (fine_full hm).of_refines (join_refines_right _ _)
  obtain ⟨hsimg, hmap⟩ := img_mul hfT hsfT
  obtain ⟨R, σ, hR, -⟩ := orders_image hfT
  have hsR : Fine s R := by
    intro v hv
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp ((hR.mem_iff).mpr hv)
    exact hsimg w' hw'
  rw [psi_eq hg (V.mul_mem hs ⟨n, hn⟩) hsfT, psi_eq hg ⟨n, hn⟩ hfT, psiAt, psiAt, hmap,
    codePhi_map hg hD hbase hR hsR, mul_assoc]

/-! ### The base cases for the six generators -/

section Bases

private theorem base_x0 :
    codePhi hg (((vine 1).split 0).leaves.map (img x0)) = g.x0 * Phi0 g ((vine 1).split 0) := by
  have e : ((vine 1).split 0).leaves.map (img x0) = (vine 2).leaves := by
    rw [show ((vine 1).split 0).leaves = [[false, false], [false, true], [true]] from rfl]
    simp only [List.map_cons, List.map_nil,
      img_eq (show Rule x0 [false, false] [false] from fun _ => rfl),
      img_eq (show Rule x0 [false, true] [true, false] from fun _ => rfl),
      img_eq (show Rule x0 [true] [true, true] from fun _ => rfl)]
    rfl
  rw [e, codePhi_eq hg (orders_leaves _), map_one, mul_one, Phi0_vine,
    Phi0_split hg.F _ 0 (by simp), Phi0_vine, one_mul, size_vine]
  simp [Gens.E, Gens.x, Gens.shiftSeq]

private theorem codePhi_vine_swap {c m : ℕ} (hm : m + 1 < c + 1) {L : List (List Bool)}
    (hL : L = List.ofFn (fun p => (vine c).addr
      (Fin.cast (size_vine c).symm (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩ p)))) :
    codePhi hg L = if m + 3 ≤ c + 1 then g.t m else g.u m := by
  have hord : Orders L (vine c)
      (Equiv.permCongr (finCongr (size_vine c).symm) (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩)) := by
    unfold Orders
    rw [hL, List.ofFn_congr (size_vine c).symm]
    rfl
  rw [codePhi_eq hg hord, Phi0_vine, one_mul, S_permCongr, g.S_swap hg]

private theorem base_x1 :
    codePhi hg (((vine 2).split 1).leaves.map (img ⇑(iota [true] x0))) =
      g.x1 * Phi0 g ((vine 2).split 1) := by
  have e : ((vine 2).split 1).leaves.map (img ⇑(iota [true] x0)) = (vine 3).leaves := by
    rw [show ((vine 2).split 1).leaves =
      [[false], [true, false, false], [true, false, true], [true, true]] from rfl]
    simp only [List.map_cons, List.map_nil,
      img_eq (show Rule ⇑(iota [true] x0) [false] [false] from fun q => by simp),
      img_eq (show Rule ⇑(iota [true] x0) [true, false, false] [true, false] from
        fun q => by simp),
      img_eq (show Rule ⇑(iota [true] x0) [true, false, true] [true, true, false] from
        fun q => by simp),
      img_eq (show Rule ⇑(iota [true] x0) [true, true] [true, true, true] from fun q => by simp)]
    rfl
  rw [e, codePhi_eq hg (orders_leaves _), map_one, mul_one, Phi0_vine,
    Phi0_split hg.F _ 1 (by simp), Phi0_vine, one_mul, size_vine]
  simp [Gens.E, Gens.x, Gens.shiftSeq]

private theorem base_t0 :
    codePhi hg ((vine 2).leaves.map (img ⇑t0)) = g.t0 * Phi0 g (vine 2) := by
  rw [Phi0_vine, mul_one, codePhi_vine_swap hg (c := 2) (m := 0) (by omega), ite_eq_left le_rfl]
  · rfl
  rw [show (vine 2).leaves = [[false], [true, false], [true, true]] from rfl]
  simp only [List.map_cons, List.map_nil,
    img_eq (show Rule ⇑t0 [false] [true, false] from fun q => by simp),
    img_eq (show Rule ⇑t0 [true, false] [false] from fun q => by simp),
    img_eq (show Rule ⇑t0 [true, true] [true, true] from fun q => by simp)]
  decide

private theorem base_t1 :
    codePhi hg ((vine 3).leaves.map (img ⇑(iota [true] t0))) = g.t1 * Phi0 g (vine 3) := by
  rw [Phi0_vine, mul_one, codePhi_vine_swap hg (c := 3) (m := 1) (by omega), ite_eq_left le_rfl]
  · rfl
  rw [show (vine 3).leaves = [[false], [true, false], [true, true, false], [true, true, true]]
    from rfl]
  simp only [List.map_cons, List.map_nil,
    img_eq (show Rule ⇑(iota [true] t0) [false] [false] from fun q => by simp),
    img_eq (show Rule ⇑(iota [true] t0) [true, false] [true, true, false] from fun q => by simp),
    img_eq (show Rule ⇑(iota [true] t0) [true, true, false] [true, false] from fun q => by simp),
    img_eq (show Rule ⇑(iota [true] t0) [true, true, true] [true, true, true] from
      fun q => by simp)]
  decide

private theorem base_u0 :
    codePhi hg ((vine 1).leaves.map (img ⇑u0)) = g.u0 * Phi0 g (vine 1) := by
  rw [Phi0_vine, mul_one, codePhi_vine_swap hg (c := 1) (m := 0) (by omega),
    ite_eq_right (by omega)]
  · rfl
  rw [show (vine 1).leaves = [[false], [true]] from rfl]
  simp only [List.map_cons, List.map_nil,
    img_eq (show Rule ⇑u0 [false] [true] from fun q => by simp),
    img_eq (show Rule ⇑u0 [true] [false] from fun q => by simp)]
  decide

private theorem base_u1 :
    codePhi hg ((vine 2).leaves.map (img ⇑(iota [true] u0))) = g.u1 * Phi0 g (vine 2) := by
  rw [Phi0_vine, mul_one, codePhi_vine_swap hg (c := 2) (m := 1) (by omega),
    ite_eq_right (by omega)]
  · rfl
  rw [show (vine 2).leaves = [[false], [true, false], [true, true]] from rfl]
  simp only [List.map_cons, List.map_nil,
    img_eq (show Rule ⇑(iota [true] u0) [false] [false] from fun q => by simp),
    img_eq (show Rule ⇑(iota [true] u0) [true, false] [true, true] from fun q => by simp),
    img_eq (show Rule ⇑(iota [true] u0) [true, true] [true, false] from fun q => by simp)]
  decide

end Bases

/-! ### What `codePhi` and `psi` do in the model -/

private theorem vine_leaves_getElem (c j : ℕ) (hj : j < (vine c).leaves.length) :
    (vine c).leaves[j] = vineLeaf c j := by
  simp only [leaves_vine] at hj ⊢
  unfold vineLeaf
  split_ifs with h
  · rw [List.getElem_append_left (by simpa using h)]
    simp
  · have hjc : j = c := by simp at hj; omega
    subst hjc
    rw [List.getElem_append_right (by simp)]
    simp

section Model

variable {φ : G →* Equiv.Perm Cantor} (hφ : g.map φ = modelGens)
include hφ

/-- If `φ` sends `g` to the model generators and `L` lists the leaves of `R` in the order `σ`,
then `φ (codePhi L)` maps the `p`-th leaf cone of the right vine with `R.size` leaves onto the cone
of `R.addr (σ p)`, the `p`-th word of `L`. -/
private theorem rule_codePhi {L : List (List Bool)} {R : PrefixTree} {σ : Equiv.Perm (Fin R.size)}
    (h : Orders L R σ) (p : Fin R.size) :
    Rule (φ (codePhi hg L)) (vineLeaf (R.size - 1) p) (R.addr (σ p)) := by
  obtain ⟨c, hc⟩ : ∃ c, R.size = c + 1 := ⟨R.size - 1, by have := size_pos R; omega⟩
  rw [codePhi_eq hg h, map_mul, ← S_permCongr hg hc]
  have hS := permRule_S hφ hg c (Equiv.permCongr (finCongr hc) σ) (Fin.cast hc p)
  simp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply, Fin.cast_cast,
    Fin.cast_eq_self, Fin.val_cast] at hS
  have hT := treeRule_Phi0 hφ hg.F R
  have hlen : ((σ p : ℕ)) < (vine (R.size - 1)).leaves.length := by
    rw [length_leaves, size_vine]; have := (σ p).2; omega
  have hR : ((σ p : ℕ)) < R.leaves.length := by rw [length_leaves]; exact (σ p).2
  have hr := (List.forall₂_iff_get.mp hT).2 (σ p) hlen hR
  simp only [List.get_eq_getElem] at hr
  rw [vine_leaves_getElem] at hr
  have hc1 : R.size - 1 = c := by omega
  rw [hc1] at hr ⊢
  exact hS.comp hr

/- **`psi` is a right inverse in the model.** If `g` satisfies the relation families and `φ`
sends `g` to the model generators, then `φ (psi f) = f` for every `f ∈ V`. This lemma is derived
here. -/
theorem map_psi {f : Equiv.Perm Cantor} (hf : f ∈ V) : φ (psi hg f) = f := by
  obtain ⟨n, hn⟩ := hf
  have hT := fine_full hn
  obtain ⟨R, σ, hR, hlen⟩ := orders_image hT
  rw [psi_eq hg ⟨n, hn⟩ hT, psiAt, map_mul, map_inv]
  apply eq_of_rules (T := full n)
  intro i
  refine ⟨img f ((full n).addr i), ?_, rule_img (hT _ (List.getElem_mem _))⟩
  have hP := treeRule_Phi0 hφ hg.F (full n)
  have hlen1 : (i : ℕ) < (vine ((full n).size - 1)).leaves.length := by
    rw [length_leaves, size_vine]; have := i.2; omega
  have hlen2 : (i : ℕ) < (full n).leaves.length := by rw [length_leaves]; exact i.2
  have hr := (List.forall₂_iff_get.mp hP).2 i hlen1 hlen2
  simp only [List.get_eq_getElem] at hr
  rw [vine_leaves_getElem] at hr
  have hc := rule_codePhi hg hφ hR (Fin.cast hlen i)
  have hword : R.addr (σ (Fin.cast hlen i)) = img f ((full n).addr i) := by
    rw [← hR.getD_eq, Fin.val_cast, getD_map_img]
  rw [hword, Fin.val_cast, show R.size - 1 = (full n).size - 1 by rw [hlen]] at hc
  exact hr.inv.comp hc

end Model

/-! ### The presented group is isomorphic to `V` -/

section Pres

private theorem fine_of_list {s : Cantor → Cantor} {D : PrefixTree} {l : List (List Bool)}
    (hD : D.leaves = l) (h : ∀ w ∈ l, ∃ v, Rule s w v) : Fine s D := by
  rw [Fine, hD]
  exact h

private theorem psi_toModel_of_mul (i : Fin 6) {f : Equiv.Perm Cantor} (hf : f ∈ V) :
    psi presGens_families (toModel (PresentedGroup.of i) * f) =
      PresentedGroup.of i * psi presGens_families f := by
  have hg := presGens_families
  rw [toModel_of]
  fin_cases i
  · refine psi_mul_of_base hg (s := x0) x0_mem ?_ (base_x0 hg) hf
    refine fine_of_list (l := [[false, false], [false, true], [true]]) rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨[false], fun _ => rfl⟩, ⟨[true, false], fun _ => rfl⟩, ⟨[true, true], fun _ => rfl⟩⟩
  · refine psi_mul_of_base hg (s := iota [true] x0) (iota_mem x0_mem _) ?_ (base_x1 hg) hf
    refine fine_of_list (l := [[false], [true, false, false], [true, false, true], [true, true]])
      rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨[false], fun q => by simp⟩, ⟨[true, false], fun q => by simp⟩,
      ⟨[true, true, false], fun q => by simp⟩, ⟨[true, true, true], fun q => by simp⟩⟩
  · refine psi_mul_of_base hg (s := t0) (swapCones_mem _ _) ?_ (base_t0 hg) hf
    refine fine_of_list (l := [[false], [true, false], [true, true]]) rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨[true, false], fun q => by simp⟩, ⟨[false], fun q => by simp⟩,
      ⟨[true, true], fun q => by simp⟩⟩
  · refine psi_mul_of_base hg (s := iota [true] t0) (iota_mem (swapCones_mem _ _) _) ?_
      (base_t1 hg) hf
    refine fine_of_list (l := [[false], [true, false], [true, true, false], [true, true, true]])
      rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨[false], fun q => by simp⟩, ⟨[true, true, false], fun q => by simp⟩,
      ⟨[true, false], fun q => by simp⟩, ⟨[true, true, true], fun q => by simp⟩⟩
  · refine psi_mul_of_base hg (s := u0) (swapCones_mem _ _) ?_ (base_u0 hg) hf
    refine fine_of_list (l := [[false], [true]]) rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨[true], fun q => by simp⟩, ⟨[false], fun q => by simp⟩⟩
  · refine psi_mul_of_base hg (s := iota [true] u0) (iota_mem (swapCones_mem _ _) _) ?_
      (base_u1 hg) hf
    refine fine_of_list (l := [[false], [true, false], [true, true]]) rfl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨[false], fun q => by simp⟩, ⟨[true, true], fun q => by simp⟩,
      ⟨[true, false], fun q => by simp⟩⟩

theorem psi_toModel_mul (w : Pres) {f : Equiv.Perm Cantor} (hf : f ∈ V) :
    psi presGens_families (toModel w * f) = w * psi presGens_families f := by
  have hw : w ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 6 → Pres)) := by
    rw [PresentedGroup.closure_range_of]
    exact Subgroup.mem_top w
  induction hw using Subgroup.closure_induction generalizing f with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact psi_toModel_of_mul i hf
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul, mul_assoc, ha (V.mul_mem (range_toModel_le ⟨b, rfl⟩) hf), hb hf, mul_assoc]
  | inv a _ ha =>
    have hf' : toModel a⁻¹ * f ∈ V := V.mul_mem (range_toModel_le ⟨a⁻¹, rfl⟩) hf
    have h := ha hf'
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h
    rw [h, inv_mul_cancel_left]

theorem toModel_injective : Function.Injective toModel := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have h := psi_toModel_mul w V.one_mem
  rw [hw, mul_one, psi_one, mul_one] at h
  exact h.symm

theorem range_toModel_eq : toModel.range = V := by
  refine le_antisymm range_toModel_le fun f hf => ⟨_, map_psi presGens_families
    presGens_map_toModel hf⟩

/-- **The presented group is Thompson's group $V$.** An isomorphism from the group with generators
$x_0, x_1, t_0, t_1, u_0, u_1$ and the thirty-four relators below onto Thompson's group $V$, the
group of the permutations $f$ of the Cantor space $\{0,1\}^{\mathbb N}$ of infinite binary sequences
(with $0$ for false and $1$ for true) for which some $n \ge 0$ has the property that for every
binary word $w$ of length $n$ there is a word $v$ with $f(wq) = vq$ for every sequence $q$, where
$wq$ is $w$ followed by $q$. It sends each generator to the permutation of the same name: $x_0$ maps
$00q$ to $0q$, $01q$ to $10q$ and $1q$ to $11q$; $t_0$ exchanges $0q$ and $10q$ and fixes the
sequences beginning with $11$; $u_0$ exchanges $0q$ and $1q$; and $x_1$, $t_1$ and $u_1$ fix every
sequence beginning with $0$ and map $1q$ to $1x_0(q)$, $1t_0(q)$ and $1u_0(q)$. In the free group on
six generators $x_0, x_1, t_0, t_1, u_0, u_1$, numbered $0, \dots, 5$ in this order, put
$y_{m+1} = x_0 y_m x_0^{-1}$ for $m \ge 1$ and each letter $y \in \{x, t, u\}$, and put
$b = x_0^{-1} x_1$. The relators are the thirty-four elements $a c^{-1}$, one for each of the
following relations $a = c$, where "$a$ commutes with $c$" stands for the relation $ac = ca$:
* $b$ commutes with $x_2$, $x_3$, $t_2$, $t_3$, $u_2$ and $u_3$;
* each of $t_0^2$, $t_1^2$, $u_0^2$, $u_1^2$, $(t_0 t_1)^3$, $(t_1 t_2)^3$, $(t_0 u_1)^3$ and
  $(t_1 u_2)^3$ equals $1$;
* $x_2$ and $x_3$ commute with $t_0$, and $x_3$ and $x_4$ commute with $t_1$;
* $t_0$ commutes with $t_2$, $t_3$, $u_2$ and $u_3$, and $t_1$ commutes with $t_3$, $t_4$, $u_3$ and
  $u_4$;
* for $m = 0$ and $m = 1$: $x_{m+1}^{-1} t_m t_{m+1} = t_m x_m^{-1}$, $t_m u_{m+1} = u_m x_m^{-1}$,
  $x_m^{-1} t_{m+1} t_m = t_m x_{m+1}^{-1}$ and $x_m^{-1} u_{m+1} t_m = u_m$.

Source: derived here. -/
noncomputable def presEquivV : Pres ≃* V :=
  MulEquiv.ofBijective (toModel.codRestrict V fun w => range_toModel_le ⟨w, rfl⟩)
    ⟨fun a b h => toModel_injective (congrArg Subtype.val h), fun f => by
      have hf : (f : Equiv.Perm Cantor) ∈ toModel.range := by
        rw [range_toModel_eq]
        exact f.2
      obtain ⟨w, hw⟩ := hf
      exact ⟨w, Subtype.ext hw⟩⟩

end Pres

end ThompsonV
