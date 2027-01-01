/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HarmoniousColoringTreesDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness of harmonious colouring on trees

There is a polynomial-time many-one reduction from SAT to harmonious colouring on trees
that preserves the answer on all bit strings, including malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees

open HarmoniousColoring (HarmoniousColoringInstance Graph HarmoniousColoringFeasible)
open Computability BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MPMParallelTwoMachinesUnitChainsWeightedCompletion
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

private abbrev Bits := List Bool

-- Each bin has room for four padded item sizes summing to B before padding.
-- The scale exceeds the number of colours outside the reserve, including the root.
private def scale (p n : ℕ) := p + n + 2
private def capacity (p n B : ℕ) := scale p n * (5 * B + 4)
private def guardSize (p n B : ℕ) := capacity p n B + scale p n
private def anchor (p n B : ℕ) := 2 * (n * guardSize p n B) + 1
private def reserve (p n B : ℕ) := anchor p n B + capacity p n B
private def demand (p n B a : ℕ) := scale p n * (B + 1 + a)

-- The root, represented by `none`, has one neighbour per non-root colour: p anchors,
-- n hubs and d reserve leaves. Hub i has one item centre and a guard for each reserve
-- colour. Only the anchors, items and guards carry additional leaves (`arity`).
private abbrev Reps (p n d : ℕ) := Fin p ⊕ Fin n ⊕ Fin d
private abbrev Centres (n d : ℕ) := Fin n ⊕ Fin n × Fin d
private abbrev Core (p n d : ℕ) := Reps p n d ⊕ Centres n d
private abbrev Palette (p n d : ℕ) := Option (Reps p n d)

private def number (p n d : ℕ) : Core p n d ≃ Fin (p + (n + d) + (n + n * d)) :=
  let r := (Equiv.sumCongr (Equiv.refl (Fin p)) finSumFinEquiv).trans finSumFinEquiv
  let m := (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv
  (Equiv.sumCongr r m).trans finSumFinEquiv

variable {p n d : ℕ}

private def parent : Core p n d → Option (Core p n d)
  | .inl _ => none
  | .inr (.inl i) => some (.inl (.inr (.inl i)))
  | .inr (.inr (i, _)) => some (.inl (.inr (.inl i)))

private def arity (A F : ℕ) (w : Fin n → ℕ) : Core p n d → ℕ
  | .inl (.inl _) => A
  | .inl (.inr _) => 0
  | .inr (.inl i) => w i
  | .inr (.inr _) => F

private abbrev Twig (a : Core p n d → ℕ) := Σ v, Fin (a v)
private abbrev Branch (a : Core p n d → ℕ) := Core p n d ⊕ Twig a

private def above {a : Core p n d → ℕ} : Branch a → Option (Branch a)
  | .inl v => (parent v).map Sum.inl
  | .inr t => some (.inl t.1)

private def Fits (a : Core p n d → ℕ) : Prop :=
  ∃ c : Option (Branch a) → Palette p n d,
    (∀ e, c (above e) ≠ c (some e)) ∧
    Function.Injective (fun e => s(c (above e), c (some e)))

private def rootList (p n d : ℕ) : List ℕ :=
  List.ofFn fun j => ((parent ((number p n d).symm j)).map
    fun v => (number p n d v).val + 1).getD 0

private def counts (a : Core p n d → ℕ) : List ℕ :=
  List.ofFn fun j => a ((number p n d).symm j)

private def attachLeaves (l : List ℕ) :=
  l.zipIdx.flatMap fun z => List.replicate z.1 (z.2 + 1)

private def buildTree (k : ℕ) (ps : List ℕ) : HarmoniousColoringInstance :=
  (ps.length + 1, ps.zipIdx.map (fun z => (z.1, z.2 + 1)), k)

private def instanceOf (a : Core p n d → ℕ) : HarmoniousColoringInstance :=
  buildTree (p + (n + d) + 1) (rootList p n d ++ attachLeaves (counts a))

-- The order of non-root vertices also indexes the edges: each vertex contributes
-- just its edge from its parent. All core vertices precede all pendant leaves.
private def branches (a : Core p n d → ℕ) : List (Branch a) :=
  (List.ofFn fun j => Sum.inl ((number p n d).symm j)) ++
    (List.finRange _).flatMap fun j =>
      let v := (number p n d).symm j
      (List.finRange (a v)).map fun k => Sum.inr ⟨v, k⟩

private theorem branches_bij (a : Core p n d → ℕ) : Function.Bijective (branches a).get := by
  let e := (number p n d).symm
  constructor
  · rw [← List.nodup_iff_injective_get, branches, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.ofFn_eq_map]
      exact (List.nodup_finRange _).map fun i j h => e.injective (Sum.inl.inj h)
    · rw [List.nodup_flatMap]
      refine ⟨fun i _ => (List.nodup_finRange _).map ?_, (List.nodup_finRange _).imp ?_⟩
      · intro j k h; cases h; rfl
      · intro i j hij x hx hy
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨l, _, he⟩ := List.mem_map.mp hy
        exact hij (e.injective (congrArg Sigma.fst (Sum.inr.inj he)).symm)
    · intro x hx y hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hy
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      simp
  · intro x
    rw [← List.mem_iff_get]
    rcases x with v | ⟨v, l⟩
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨number p n d v, by simp⟩)
    · apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨number p n d v, by simp, ?_⟩
      dsimp only
      rw [Equiv.symm_apply_apply]
      exact List.mem_map.mpr ⟨l, by simp, rfl⟩

private noncomputable def nodeId (a : Core p n d → ℕ) :
    Option (Branch a) ≃ Fin ((branches a).length + 1) :=
  (Equiv.optionCongr (Equiv.ofBijective _ (branches_bij a)).symm).trans (finSuccEquiv _).symm

private theorem nodeId_core (a : Core p n d → ℕ) (v : Core p n d) :
    (nodeId a (some (.inl v))).val = (number p n d v).val + 1 := by
  have hv := (number p n d v).isLt
  let j : Fin (branches a).length := ⟨(number p n d v).val, by simp [branches]; omega⟩
  have hj : (branches a).get j = .inl v := by
    simp only [List.get_eq_getElem, branches, j]
    rw [List.getElem_append_left (by simp), List.getElem_ofFn]
    simp
  let e := Equiv.ofBijective _ (branches_bij a)
  have he : e.symm (.inl v) = j := e.symm_apply_eq.mpr hj.symm
  change (e.symm (.inl v)).val + 1 = _
  rw [he]

private theorem zip_ofFn {α : Type} {m : ℕ} (f : Fin m → α) :
    (List.ofFn f).zipIdx = (List.finRange m).map fun j => (f j, j.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem branch_parents (a : Core p n d → ℕ) :
    (branches a).map (fun u => (nodeId a (above u)).val) =
      rootList p n d ++ attachLeaves (counts a) := by
  conv_lhs => arg 2; unfold branches
  rw [List.map_append, List.map_ofFn, List.map_flatMap]
  congr 1
  · apply congrArg List.ofFn; funext j
    simp only [Function.comp_apply, above]
    cases parent ((number p n d).symm j) with
    | none => rfl
    | some v => exact nodeId_core a v
  · unfold attachLeaves counts
    rw [zip_ofFn, List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    rw [List.map_map]
    simp only [Function.comp_def, above, nodeId_core, Equiv.apply_symm_apply]
    rw [← List.ofFn_eq_map, List.ofFn_const]

private theorem earlier {a : Core p n d → ℕ} (v : Branch a) :
    (nodeId a (above v)).val < (nodeId a (some v)).val := by
  rcases v with r | ⟨u, l⟩
  · rw [nodeId_core]
    rcases r with r | i | ⟨i, j⟩
    · exact Nat.zero_lt_succ _
    · change (nodeId a (some (.inl (.inl (.inr (.inl i)))))).val < _
      rw [nodeId_core]
      change p + i.val + 1 < p + (n + d) + i.val + 1
      omega
    · change (nodeId a (some (.inl (.inl (.inr (.inl i)))))).val < _
      rw [nodeId_core]
      change p + i.val + 1 < p + (n + d) + (n + (finProdFinEquiv (i, j)).val) + 1
      omega
  · let e := Equiv.ofBijective _ (branches_bij a)
    let j := e.symm (.inr ⟨u, l⟩)
    have hj : (branches a).get j = .inr ⟨u, l⟩ := e.apply_symm_apply _
    have hu := (number p n d u).isLt
    change (nodeId a (some (.inl u))).val < j.val + 1
    rw [nodeId_core]
    by_contra! hbad
    change (branches a)[j.val] = .inr ⟨u, l⟩ at hj
    unfold branches at hj
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; omega), List.getElem_ofFn] at hj
    cases hj

private noncomputable def arc {a : Core p n d → ℕ} (u : Branch a) : ℕ × ℕ :=
  ((nodeId a (above u)).val, (nodeId a (some u)).val)

private theorem numbered (a : Core p n d → ℕ) :
    instanceOf a = ((branches a).length + 1, (branches a).map arc, p + (n + d) + 1) := by
  unfold instanceOf buildTree
  rw [← branch_parents, List.length_map]
  congr 2
  apply List.ext_getElem (by simp)
  intro i hi hj
  let e := Equiv.ofBijective _ (branches_bij a)
  have hi' : i < (branches a).length := by simpa using hj
  let j : Fin (branches a).length := ⟨i, hi'⟩
  have he : e.symm ((branches a)[i]) = j := e.symm_apply_apply j
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, arc, Prod.mk.injEq, true_and]
  change i + 1 = (e.symm ((branches a)[i])).val + 1
  rw [he]

private theorem pair_inj (a : Core p n d → ℕ) :
    Function.Injective (fun u => s(nodeId a (above u), nodeId a (some u))) := by
  intro u v eq
  rcases Sym2.eq_iff.mp eq with ⟨_, e⟩ | ⟨e, f⟩
  · exact Option.some.inj ((nodeId a).injective e)
  · have h := earlier u
    rw [e, f] at h
    exact (Nat.lt_asymm h (earlier v)).elim

private theorem tree_spec (a : Core p n d → ℕ) :
    WellFormed (instanceOf a) ∧ (HarmoniousColoringFeasible (instanceOf a) ↔ Fits a) := by
  classical
  rw [numbered]
  let k := p + (n + d) + 1
  let i : HarmoniousColoringInstance := ((branches a).length + 1, (branches a).map arc, k)
  let v := nodeId a
  let G := Graph i
  have edges (u : Branch a) : arc u ∈ i.2.1 :=
    List.mem_map.mpr ⟨u, List.mem_iff_get.mpr ((branches_bij a).surjective u), rfl⟩
  have adj (u : Branch a) : G.Adj (v (above u)) (v (some u)) :=
    ⟨fun h => (earlier u).ne (congrArg Fin.val h), Or.inl (edges u)⟩
  have edge_cases {x y : Fin i.1} (h : G.Adj x y) :
      ∃ u, s(x, y) = s(v (above u), v (some u)) := by
    rcases h.2 with h | h
    · obtain ⟨u, _, he⟩ := List.mem_map.mp h
      exact ⟨u, by rw [Fin.ext (Prod.mk.inj he).1.symm, Fin.ext (Prod.mk.inj he).2.symm]⟩
    · obtain ⟨u, _, he⟩ := List.mem_map.mp h
      exact ⟨u, by rw [Fin.ext (Prod.mk.inj he).1.symm, Fin.ext (Prod.mk.inj he).2.symm,
        Sym2.eq_swap]⟩
  constructor
  · have connected : G.Connected := by
      have core (u : Core p n d) : G.Reachable (v none) (v (some (.inl u))) := by
        rcases u with r | j | ⟨j, t⟩
        · exact (adj (.inl (.inl r))).reachable
        · exact (adj (.inl (.inl (.inr (.inl j))))).reachable.trans
            (adj (.inl (.inr (.inl j)))).reachable
        · exact (adj (.inl (.inl (.inr (.inl j))))).reachable.trans
            (adj (.inl (.inr (.inr (j, t))))).reachable
      have all (x : Fin i.1) : G.Reachable (v none) x := by
        obtain ⟨_ | u | ⟨u, l⟩, rfl⟩ := v.surjective x
        · exact .rfl
        · exact core u
        · exact (core u).trans (adj (.inr ⟨u, l⟩)).reachable
      exact ⟨fun x y => (all x).symm.trans (all y)⟩
    refine ⟨⟨⟨?_, ?_⟩, Nat.zero_lt_succ _⟩, SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨connected, ?_⟩⟩
    · exact (List.nodup_iff_injective_get.mpr (branches_bij a).injective).map
        fun u w h => Option.some.inj (v.injective (Fin.ext (Prod.mk.inj h).2))
    · intro e he
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp he
      refine ⟨(v (above u)).isLt, (v (some u)).isLt, (earlier u).ne, ?_⟩
      intro h
      obtain ⟨z, _, hz⟩ := List.mem_map.mp h
      have hlt := earlier z
      rw [(Prod.mk.inj hz).1, (Prod.mk.inj hz).2] at hlt
      exact Nat.lt_asymm hlt (earlier u)
    · let f : Branch a → G.edgeSet := fun u => ⟨s(v (above u), v (some u)), adj u⟩
      have hf : Function.Bijective f := by
        refine ⟨fun _ _ e => pair_inj a (congrArg Subtype.val e), ?_⟩
        rintro ⟨z, hz⟩
        induction z using Sym2.inductionOn with
        | _ x y =>
          obtain ⟨u, hu⟩ := edge_cases (x := x) (y := y) hz
          exact ⟨u, Subtype.ext hu.symm⟩
      change Nat.card G.edgeSet + 1 = Nat.card (Fin ((branches a).length + 1))
      rw [← Nat.card_congr (Equiv.ofBijective f hf),
        ← Nat.card_congr (Equiv.ofBijective _ (branches_bij a)), Nat.card_fin, Nat.card_fin]
  · let e : Palette p n d ≃ Fin k := Fintype.equivFinOfCardEq (by simp [Palette, Reps, k])
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun x => e.symm (c (v x)), fun u => e.symm.injective.ne (c.valid (adj u)), ?_⟩
      intro u z he
      exact pair_inj a (hc _ _ _ _ (adj u) (adj z) (Sym2.map.injective e.symm.injective he))
    · rintro ⟨c, hp, hc⟩
      let col : Fin i.1 → Fin k := fun x => e (c (v.symm x))
      have val (x : Option (Branch a)) : col (v x) = e (c x) := by simp [col]
      have valid : ∀ {x y : Fin i.1}, G.Adj x y → col x ≠ col y := by
        intro x y h
        obtain ⟨u, hu⟩ := edge_cases h
        have hne : col (v (above u)) ≠ col (v (some u)) := by
          rw [val, val]; exact e.injective.ne (hp u)
        rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
      refine ⟨SimpleGraph.Coloring.mk col valid, ?_⟩
      intro x y z t h g he
      obtain ⟨u, hu⟩ := edge_cases h
      obtain ⟨w, hw⟩ := edge_cases g
      change Sym2.map col s(x, y) = Sym2.map col s(z, t) at he
      rw [hu, hw, Sym2.map_mk, Sym2.map_mk, val, val, val, val] at he
      have : u = w := hc (Sym2.map.injective e.injective he)
      rw [hu, hw, this]

private def degrees (p B : ℕ) (as : List ℕ) : Core p as.length (reserve p as.length B) → ℕ :=
  arity (anchor p as.length B) (guardSize p as.length B)
    (fun i => demand p as.length B (as.get i))

private def group (b : Fin n → Fin p) (q : Fin p) :=
  Finset.univ.filter fun i => b i = q

private abbrev Slots (A : ℕ) (w : Fin n → ℕ) (b : Fin n → Fin p) (q : Fin p) :=
  Fin A ⊕ (Σ i : ↥(group b q), Fin (w i.val))

private theorem card_slots (A : ℕ) (w : Fin n → ℕ) (b : Fin n → Fin p) (q : Fin p) :
    Fintype.card (Slots A w b q) = A + ∑ i ∈ group b q, w i := by
  simp only [Slots, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_coe_sort]

private theorem mem_group (b : Fin n → Fin p) (i : Fin n) : i ∈ group b (b i) := by
  simp [group]

private def shift {m : ℕ} (h : 2 * m < d) (j : Fin d) (t : Fin m) : Fin d :=
  ⟨(j.val + (t.val + 1)) % d, Nat.mod_lt _ (by omega)⟩

private theorem shift_ne {m : ℕ} (h : 2 * m < d) (j : Fin d) (t : Fin m) :
    j ≠ shift h j t := by
  intro he
  have e : j.val + 0 ≡ j.val + (t.val + 1) [MOD d] := by
    calc
      _ = (j.val + (t.val + 1)) % d := congrArg Fin.val he
      _ ≡ _ [MOD d] := Nat.mod_modEq _ _
  have h0 := Nat.ModEq.add_left_cancel (Nat.ModEq.refl j.val) e
  have := h0.eq_of_lt_of_lt (by omega) (by omega)
  omega

private theorem shift_inj {m : ℕ} (h : 2 * m < d) (j : Fin d) :
    Function.Injective (shift h j) := by
  intro t u e
  have he : j.val + (t.val + 1) ≡ j.val + (u.val + 1) [MOD d] := congrArg Fin.val e
  have hu := Nat.ModEq.add_left_cancel (Nat.ModEq.refl j.val) he
  exact Fin.ext (Nat.add_right_cancel (hu.eq_of_lt_of_lt (by omega) (by omega)))

private theorem shift_asymm {m : ℕ} (h : 2 * m < d) {j k : Fin d} {t u : Fin m}
    (e : j = shift h k u) (e' : shift h j t = k) : False := by
  have a : j.val ≡ k.val + (u.val + 1) [MOD d] := by
    calc
      _ = (k.val + (u.val + 1)) % d := congrArg Fin.val e
      _ ≡ _ [MOD d] := Nat.mod_modEq _ _
  have b : k.val ≡ j.val + (t.val + 1) [MOD d] := by
    calc
      _ = (j.val + (t.val + 1)) % d := congrArg Fin.val e'.symm
      _ ≡ _ [MOD d] := Nat.mod_modEq _ _
  have hc : j.val + 0 ≡ j.val + (t.val + 1 + (u.val + 1)) [MOD d] := by
    rw [Nat.add_zero, ← Nat.add_assoc]; exact a.trans (b.add_right _)
  have hc' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl j.val) hc
  have := hc'.eq_of_lt_of_lt (by omega) (by omega)
  omega

-- For each bin colour, allocate distinct reserve colours to the anchor leaves and
-- the leaves of all items packed in the bin. The guards use reserve-reserve pairs:
-- their offsets lie in strictly less than half the cycle, so no pair is reversed.
private theorem make_colouring {A F : ℕ} {w : Fin n → ℕ} (b : Fin n → Fin p)
    (hd : 2 * (n * F) < d) (fill : ∀ q, Slots A w b q ↪ Fin d) :
    Fits (arity (p := p) (d := d) A F w) := by
  let col : Option (Branch (arity (p := p) (d := d) A F w)) → Palette p n d
    | none => none
    | some (.inl (.inl r)) => some r
    | some (.inl (.inr (.inl i))) => some (.inl (b i))
    | some (.inl (.inr (.inr (_, j)))) => some (.inr (.inr j))
    | some (.inr ⟨.inl (.inl q), l⟩) => some (.inr (.inr (fill q (.inl l))))
    | some (.inr ⟨.inl (.inr _), l⟩) => Fin.elim0 l
    | some (.inr ⟨.inr (.inl i), l⟩) =>
        some (.inr (.inr (fill (b i) (.inr ⟨⟨i, mem_group b i⟩, l⟩))))
    | some (.inr ⟨.inr (.inr (i, j)), l⟩) =>
        some (.inr (.inr (shift hd j (finProdFinEquiv (i, l)))))
  refine ⟨col, ?_, ?_⟩
  · rintro (r | ⟨v, l⟩)
    · rcases r with r | i | ⟨i, j⟩ <;> simp [col, above, parent]
    · rcases v with (q | r) | i | ⟨i, j⟩
      · simp [col, above]
      · exact Fin.elim0 l
      · simp [col, above]
      · simpa [col, above] using shift_ne hd j (finProdFinEquiv (i, l))
  · rintro (r | ⟨v, l⟩) (s | ⟨u, k⟩) he
    · rcases r with r | i | ⟨i, j⟩ <;> rcases s with s | t | ⟨t, z⟩ <;>
        simp [col, above, parent] at he ⊢ <;> tauto
    · rcases u with (q | r') | t | ⟨t, z⟩
      · rcases r with r | i | ⟨i, j⟩ <;> simp [col, above, parent] at he
      · exact Fin.elim0 k
      · rcases r with r | i | ⟨i, j⟩ <;> simp [col, above, parent] at he
      · rcases r with r | i | ⟨i, j⟩ <;> simp [col, above, parent] at he
    · rcases v with (q | r') | i | ⟨i, j⟩
      · rcases s with s | t | ⟨t, z⟩ <;> simp [col, above, parent] at he
      · exact Fin.elim0 l
      · rcases s with s | t | ⟨t, z⟩ <;> simp [col, above, parent] at he
      · rcases s with s | t | ⟨t, z⟩ <;> simp [col, above, parent] at he
    · rcases v with (q | r) | i | ⟨i, j⟩ <;> rcases u with (q' | s) | t | ⟨t, z⟩
      all_goals try exact Fin.elim0 l
      all_goals try exact Fin.elim0 k
      all_goals rw [Sym2.eq_iff] at he
      all_goals simp only [col, above, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, and_false, or_false] at he
      · obtain ⟨rfl, he⟩ := he
        have := (fill q).injective he
        cases this; rfl
      · obtain ⟨rfl, he⟩ := he
        cases (fill _).injective he
      · obtain ⟨e, he⟩ := he
        subst q'; cases (fill _).injective he
      · obtain ⟨e, he⟩ := he
        have aux : ∀ (q : Fin p) (h : t ∈ group b q) (k : Fin (w t)),
            b i = q → fill (b i) (.inr ⟨⟨i, mem_group b i⟩, l⟩) = fill q (.inr ⟨⟨t, h⟩, k⟩) →
            i = t := by
          rintro _ h k rfl h'
          exact congrArg (fun u => u.1.val) (Sum.inr.inj ((fill _).injective h'))
        obtain rfl := aux (b t) (mem_group b t) k e he
        cases (fill _).injective he; rfl
      · rcases he with ⟨rfl, h⟩ | ⟨h, h'⟩
        · have hx := finProdFinEquiv.injective (shift_inj hd _ h)
          cases hx; rfl
        · exact (shift_asymm hd h h').elim

private theorem sum_demand (p B : ℕ) (as : List ℕ) (s : Finset (Fin as.length)) :
    (∑ i ∈ s, demand p as.length B (as.get i)) =
      scale p as.length * (s.card * (B + 1) + ∑ i ∈ s, as.get i) := by
  simp [demand, ← Finset.mul_sum, Finset.sum_add_distrib]

private theorem colour_of_packing (p B : ℕ) (as : List ℕ) (h : ExactFourBin p B as) :
    Fits (degrees p B as) := by
  classical
  obtain ⟨b, hcard, hsum⟩ := h
  apply make_colouring b (by unfold reserve anchor; omega)
  intro q
  refine Classical.choice (Function.Embedding.nonempty_of_card_le ?_)
  rw [card_slots, Fintype.card_fin, sum_demand]
  unfold group reserve capacity
  rw [hcard, hsum]
  exact le_of_eq (by ring)

-- All children of parents with one common colour have distinct colours, even
-- when their parents are different vertices.
private theorem load_bound {a : Core p n d → ℕ} {c : Option (Branch a) → Palette p n d}
    (hc : Function.Injective (fun e => s(c (above e), c (some e))))
    {X : Type} [Fintype X] (f : X → Branch a) (hf : Function.Injective f)
    (z : Palette p n d) (hz : ∀ x, c (above (f x)) = z) :
    Fintype.card X ≤ p + (n + d) + 1 := by
  have hi : Function.Injective (fun x => c (some (f x))) := by
    intro x y he
    apply hf; apply hc
    simp only [hz, he]
  simpa [Palette, Reps] using Fintype.card_le_of_injective _ hi

-- The child counts exclude hub colours at all centres, and bin colours at guards.
-- Thus every hub uses all reserve colours on its guards and a bin colour on its item.
private theorem bins_of_fit {A F : ℕ} {w : Fin n → ℕ} (hA : p + (n + d) + 1 < A + F)
    (hF : p + n + 1 < F) (hw : ∀ i, p + n + 1 < w i)
    (h : Fits (arity (p := p) (d := d) A F w)) :
    ∃ b : Fin n → Fin p, ∀ q, A + ∑ i ∈ group b q, w i ≤ p + (n + d) + 1 := by
  classical
  let a := arity (p := p) (d := d) A F w
  obtain ⟨c, hproper, hc⟩ := h
  let rep : Palette p n d → Palette p n d := fun r => c (r.map fun x => .inl (.inl x))
  have hrep : Function.Injective rep := by
    rintro (_ | r) (_ | s) he
    · rfl
    · exact (hproper (.inl (.inl s)) he).elim
    · exact (hproper (.inl (.inl r)) he.symm).elim
    · have eq : (Sum.inl (.inl r) : Branch a) = .inl (.inl s) :=
        hc (congrArg (fun x => s(c none, x)) he)
      rw [Sum.inl.inj (Sum.inl.inj eq)]
  have hr := (Finite.injective_iff_surjective.mp hrep)
  let hub (i : Fin n) : Reps p n d := .inr (.inl i)
  let item (i : Fin n) : Core p n d := .inr (.inl i)
  let guard (i : Fin n) (j : Fin d) : Core p n d := .inr (.inr (i, j))
  let bin (q : Fin p) : Core p n d := .inl (.inl q)
  let paint (v : Core p n d) := c (some (.inl v))
  have notRoot (v : Centres n d) : paint (.inr v) ≠ rep none := by
    intro e
    rcases v with i | ⟨i, j⟩
    · have he : (Sum.inl (.inr (.inl i)) : Branch a) = .inl (.inl (hub i)) := by
        apply hc
        change s(paint (.inl (hub i)), paint (item i)) = s(rep none, paint (.inl (hub i)))
        rw [show paint (item i) = rep none from e, Sym2.eq_swap]
      cases he
    · have he : (Sum.inl (.inr (.inr (i, j))) : Branch a) = .inl (.inl (hub i)) := by
        apply hc
        change s(paint (.inl (hub i)), paint (guard i j)) = s(rep none, paint (.inl (hub i)))
        rw [show paint (guard i j) = rep none from e, Sym2.eq_swap]
      cases he
  have notHub (v : Centres n d) (i : Fin n) : paint (.inr v) ≠ rep (some (hub i)) := by
    intro he
    let f : Fin d ⊕ Fin (a (.inr v)) → Branch a
      | .inl j => .inl (guard i j)
      | .inr l => .inr ⟨.inr v, l⟩
    have hfi : Function.Injective f := by
      rintro (j | l) (k | t) eq <;>
        simp only [f, guard, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and,
          reduceCtorEq] at eq ⊢ <;> cases eq <;> rfl
    have hbound := load_bound hc f hfi (rep (some (hub i))) (by
      rintro (j | l)
      · rfl
      · exact he)
    simp only [Fintype.card_sum, Fintype.card_fin] at hbound
    rcases v with t | ⟨t, j⟩
    · change d + w t ≤ _ at hbound; have := hw t; omega
    · change d + F ≤ _ at hbound; omega
  have notBin (i : Fin n) (j : Fin d) (q : Fin p) : paint (guard i j) ≠ paint (bin q) := by
    intro he
    let f : Fin A ⊕ Fin F → Branch a
      | .inl t => .inr ⟨bin q, t⟩
      | .inr l => .inr ⟨guard i j, l⟩
    have hfi : Function.Injective f := by
      rintro (t | l) (u | k) eq <;> simp only [f, Sum.inr.injEq] at eq <;> cases eq <;> rfl
    have hbound := load_bound hc f hfi (paint (bin q)) (by
      rintro (t | l)
      · rfl
      · exact he)
    simp only [Fintype.card_sum, Fintype.card_fin] at hbound
    omega
  have assign (i : Fin n) : ∃ q, paint (item i) = paint (bin q) := by
    have dummy (j : Fin d) : ∃ k : Fin d, paint (guard i j) = rep (some (.inr (.inr k))) := by
      obtain ⟨_ | q | t | k, eq⟩ := hr (paint (guard i j))
      · exact (notRoot _ eq.symm).elim
      · exact (notBin i j q eq.symm).elim
      · exact (notHub _ t eq.symm).elim
      · exact ⟨k, eq.symm⟩
    choose g hg using dummy
    have inj : Function.Injective g := by
      intro j k eq
      have same := (hg j).trans ((congrArg (fun l => rep (some (.inr (.inr l)))) eq).trans
        (hg k).symm)
      have e : (Sum.inl (guard i j) : Branch a) = .inl (guard i k) :=
        hc (congrArg (fun x => s(paint (.inl (hub i)), x)) same)
      simpa [guard] using e
    obtain ⟨_ | q | t | k, eq⟩ := hr (paint (item i))
    · exact (notRoot _ eq.symm).elim
    · exact ⟨q, eq.symm⟩
    · exact (notHub _ t eq.symm).elim
    · obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.mp inj k
      have e : (Sum.inl (guard i j) : Branch a) = .inl (item i) :=
        hc (congrArg (fun x => s(paint (.inl (hub i)), x)) ((hg j).trans eq))
      cases e
  choose b hb using assign
  refine ⟨b, fun q => ?_⟩
  let f : Slots A w b q → Branch a
    | .inl t => .inr ⟨bin q, t⟩
    | .inr ⟨i, k⟩ => .inr ⟨item i.val, k⟩
  have hfi : Function.Injective f := by
    rintro (t | ⟨i, l⟩) (u | ⟨j, k⟩) eq <;> simp only [f, Sum.inr.injEq] at eq
    · cases eq; rfl
    · cases eq
    · cases eq
    · have hij : i = j := Subtype.ext (Sum.inl.inj (Sum.inr.inj (congrArg Sigma.fst eq)))
      subst j; cases eq; rfl
  rw [← card_slots]
  refine load_bound hc f hfi (paint (bin q)) ?_
  rintro (t | ⟨i, k⟩)
  · rfl
  · exact (hb i.val).trans (congrArg (fun r => paint (bin r)) (Finset.mem_filter.mp i.prop).2)

private theorem packing_of_colour (p B : ℕ) (as : List ℕ) (hl : as.length = 4 * p)
    (hs : as.sum = p * B) (h : Fits (degrees p B as)) : ExactFourBin p B as := by
  let n := as.length
  have hpos : p + n + 1 < scale p n := by unfold scale; omega
  have hw (i : Fin n) : p + n + 1 < demand p n B (as.get i) := by
    exact hpos.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨b, hb⟩ := bins_of_fit (w := fun i => demand p n B (as.get i))
    (p := p) (d := reserve p n B) (A := anchor p n B) (F := guardSize p n B)
    (by unfold reserve guardSize; omega) (by unfold guardSize; omega) hw h
  have load (q : Fin p) :
      (group b q).card * (B + 1) + ∑ i ∈ group b q, as.get i ≤ 5 * B + 4 := by
    have hq := hb q
    rw [sum_demand] at hq
    unfold reserve capacity at hq
    by_contra! he
    have hm := Nat.mul_le_mul_left (scale p n) he
    rw [Nat.mul_succ] at hm
    change p + as.length + 1 < scale p as.length at hpos
    unfold n at *; omega
  have hfour (q : Fin p) : (group b q).card ≤ 4 := by
    have := load q
    by_contra! he
    have hh := Nat.mul_le_mul_right (B + 1) he
    omega
  have eq4 : ∀ q, (group b q).card = 4 := by
    have he := Finset.sum_fiberwise Finset.univ b (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at he
    apply fun q => (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (g := fun _ => 4)
      (fun i _ => hfour i)).mp ?_ q (Finset.mem_univ _)
    simpa [group, n, hl, Nat.mul_comm] using he
  refine ⟨b, eq4, ?_⟩
  have le (q : Fin p) : ∑ i ∈ group b q, as.get i ≤ B := by
    have hq := load q; rw [eq4] at hq; omega
  intro q
  apply (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (g := fun _ => B)
    (fun i _ => le i)).mp ?_ q (Finset.mem_univ _)
  unfold group
  rw [Finset.sum_fiberwise, ← List.sum_ofFn, List.ofFn_get, hs]
  simp

private abbrev Input := Bits × List (ℕ × ℕ)
private def bins (g : Input) := (9 * g.1.length + 3) * g.2.length
private def radix (g : Input) := (4 * g.1.length + 1) * g.2.length
private def target (g : Input) := instanceOf
  (degrees (bins g) (binTarget (radix g)) (colorItems g.1.length g.2))

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul natSub const singleton cons listMap
  listFlatMap)

private def Unary {X : Type} [BitstringEncoding X] (f : X → ℕ) : Prop :=
  PolyRaw (fun x => List.replicate (f x) false)

section Unary
variable {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y] {f g : X → ℕ}

private theorem Unary.raw (hf : Unary f) : PolyRaw f :=
  (PolyRaw.comp hf PolyRaw.length).congr fun _ => List.length_replicate

private theorem Unary.const (k : ℕ) : Unary (fun _ : X => k) := PolyRaw.const _

private theorem Unary.of_length {l : X → List Y} (hl : PolyRaw l) :
    Unary (fun x => (l x).length) :=
  (listMap (f := fun _ _ => false) hl (PolyRaw.const false)).congr fun _ => by simp

private theorem Unary.add (hf : Unary f) (hg : Unary g) : Unary (fun x => f x + g x) :=
  (PolyRaw.append hf hg).congr fun _ => (List.replicate_add ..).symm

private theorem Unary.mul (hf : Unary f) (hg : Unary g) : Unary (fun x => f x * g x) := by
  have h := listMap (f := fun x _ => List.replicate (g x) false) hf (fst.comp hg)
  exact (h.comp PolyRaw.flatten).congr fun x => by simp [List.flatten_replicate_replicate]

private theorem Unary.range (hf : Unary f) : PolyRaw (fun x => List.range (f x)) :=
  (PolyRaw.comp hf PolyRaw.rangeLength).congr fun x => by simp

private theorem Unary.rep (hf : Unary f) {y : X → Y} (hy : PolyRaw y) :
    PolyRaw (fun x => List.replicate (f x) (y x)) :=
  (listMap (f := fun x _ => y x) hf (fst.comp hy)).congr fun _ => by simp

private theorem Unary.pred (hf : Unary f) : Unary (fun x => f x - 1) := by
  have h : PolyRaw (fun l : Bits => List.range (l.length - 1)) :=
    PolyRaw.range (natSub PolyRaw.length (PolyRaw.const 1)) Polynomial.X fun l => by
      simpa using (Nat.sub_le l.length 1).trans (PolyRaw.length_le_encode_list l)
  exact (PolyRaw.comp hf h).listMap (f := fun _ _ => false) (PolyRaw.const false) |>.congr
    fun _ => by simp

private theorem raw_if_lt (hf : PolyRaw f) (hg : PolyRaw g) {a b : X → Y}
    (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => if f x < g x then a x else b x) :=
  (PolyRaw.ite ((pair hf hg).comp PolyRaw.natLt) ha hb).congr fun x => by simp

private theorem raw_if_eq (hf : PolyRaw f) (hg : PolyRaw g) {a b : X → Y}
    (ha : PolyRaw a) (hb : PolyRaw b) :
    PolyRaw (fun x => if f x = g x then a x else b x) :=
  (PolyRaw.ite ((pair hf hg).comp PolyRaw.natEq) ha hb).congr fun x => by simp

private theorem raw_mod (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x % g x) :=
  (natSub hf (natMul (PolyRaw.natDiv hf hg) hg)).congr fun _ => (Nat.mod_eq_sub_div_mul ..).symm

private theorem raw_binVal {q a b c d e : X → ℕ} (hq : PolyRaw q) (ha : PolyRaw a)
    (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d) (he : PolyRaw e) :
    PolyRaw (fun x => binVal (q x) (a x) (b x) (c x) (d x) (e x)) := by
  have hr := natMul (const 4) hq
  have hr2 := natMul hr hr
  have hr3 := natMul hr2 hr
  exact (natAdd (natAdd (natAdd (natAdd (natMul ha (natMul (const 9) hr3))
    (natMul hb (natMul (const 9) hr2))) (natMul hc (natMul (const 9) hr)))
    (natMul hd (const 9))) he).congr fun _ => by simp [binVal, pow_succ]

end Unary

private theorem polyN : Unary (fun g : Input => g.1.length) := Unary.of_length fst
private theorem polyM : Unary (fun g : Input => g.2.length) := Unary.of_length snd
private theorem polyBins : Unary bins := ((Unary.const 9 |>.mul polyN).add (.const 3)).mul polyM
private theorem polyRadix : Unary radix := ((Unary.const 4 |>.mul polyN).add (.const 1)).mul polyM

private theorem polyB : Unary (fun g : Input => binTarget (radix g)) := by
  have r := (Unary.const 4).mul polyRadix
  have t := polyRadix.pred
  have h := (((((Unary.const 85).mul ((Unary.const 9).mul ((r.mul r).mul r))).add
    (t.mul ((Unary.const 9).mul (r.mul r)))).add (t.mul ((Unary.const 9).mul r))).add
    (t.mul (.const 9))).add (.const 5)
  exact PolyRaw.congr h fun _ => by simp [binTarget, binVal, pow_succ]

private theorem polyFree (c : ℕ) :
    PolyRaw (fun g : Input => freeTriples g.1.length g.2.length c) := by
  have hn : PolyRaw (fun p : Input × ℕ => p.1.1.length) := fst.comp polyN.raw
  have hm : PolyRaw (fun p : Input × ℕ => p.1.2.length) := fst.comp polyM.raw
  have k := natAdd (natMul (natMul (const 3) hn) hm) (natMul snd (natAdd hn (const 1)))
  exact listMap (f := fun g e =>
    let v := 3 * g.1.length * g.2.length + e * (g.1.length + 1)
    (v + 2, v + c, v + g.1.length)) polyM.range
    (pair (natAdd k (const 2)) (pair (natAdd k (const c)) (natAdd k hn)))

private theorem polyGrid (c : ℕ) :
    PolyRaw (fun g : Input => passTriples g.1.length g.2.length c) ∧
    PolyRaw (fun g : Input => absorbTriples g.1.length g.2.length c) := by
  have hn : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.1.1.length) := fst.comp (fst.comp polyN.raw)
  have hm : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.1.2.length) := fst.comp (fst.comp polyM.raw)
  have hv : PolyRaw (fun p : (Input × ℕ) × ℕ => p.1.2) := fst.comp snd
  have u := natAdd (natMul (const 3) (natAdd (natMul snd hn) hv)) (const c)
  have t := natAdd (natAdd (natMul (natMul (const 3) hn) hm)
    (natMul snd (natAdd hn (const 1)))) hv
  have z := natAdd (natMul (const 3) (natAdd
    (natMul (raw_mod (natAdd snd (const 1)) hm) hn) hv)) (const c)
  have grid {f : Input → ℕ → ℕ → ℕ × ℕ × ℕ}
      (hf : PolyRaw (fun p : (Input × ℕ) × ℕ => f p.1.1 p.1.2 p.2)) :
      PolyRaw (fun g : Input => (List.range g.1.length).flatMap fun v =>
        (List.range g.2.length).map (f g v)) :=
    listFlatMap (f := fun g v => (List.range g.2.length).map (f g v)) polyN.range
      (listMap (f := fun p e => f p.1 p.2 e) (fst.comp polyM.range) hf)
  exact ⟨grid (f := fun g v e =>
    let j := 3 * (e * g.1.length + v) + c
    (j, j, 3 * g.1.length * g.2.length + e * (g.1.length + 1) + v)) (pair u (pair u t)),
    grid (f := fun g v e =>
      let j := 3 * (e * g.1.length + v) + c
      (j, 3 * (((e + 1) % g.2.length) * g.1.length + v) + c, j)) (pair u (pair z u))⟩

private def port (c : ℕ) (p : Input × ℕ) (r : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  let n := p.1.1.length
  let k := 3 * n * p.1.2.length + r.2 * (n + 1)
  let u := 3 * (r.2 * n + p.2) + c
  if p.2 = r.1.1 then (k, k + c, u) else if p.2 = r.1.2 then (k + 1, k + c, u)
  else
    let z := k + 3 + dummyRank r.1.1 r.1.2 p.2
    (z, z, u)

private theorem polyPort (c : ℕ) : PolyRaw (fun g : Input => portTriples g.1.length g.2 c) := by
  let T := (Input × ℕ) × (ℕ × ℕ) × ℕ
  have hn : PolyRaw (fun p : T => p.1.1.1.length) := fst.comp (fst.comp polyN.raw)
  have hm : PolyRaw (fun p : T => p.1.1.2.length) := fst.comp (fst.comp polyM.raw)
  have hv : PolyRaw (fun p : T => p.1.2) := fst.comp snd
  have x : PolyRaw (fun p : T => p.2.1.1) := snd_fst.comp fst
  have y : PolyRaw (fun p : T => p.2.1.2) := snd_fst.comp snd
  have k := natAdd (natMul (natMul (const 3) hn) hm) (natMul snd_snd (natAdd hn (const 1)))
  have u := natAdd (natMul (const 3) (natAdd (natMul snd_snd hn) hv)) (const c)
  have rank := natSub (natSub hv (raw_if_lt x hv (const 1) (const 0)))
    (raw_if_lt y hv (const 1) (const 0))
  have z := natAdd (natAdd k (const 3)) rank
  have h : PolyRaw (fun p : T => port c p.1 p.2) := raw_if_eq hv x
    (pair k (pair (natAdd k (const c)) u)) (raw_if_eq hv y
      (pair (natAdd k (const 1)) (pair (natAdd k (const c)) u)) (pair z (pair z u)))
  have he : PolyRaw (fun p : Input × ℕ => p.1.2.zipIdx.map (port c p)) :=
    PolyRaw.listMapIdx (f := port c) (fst.comp snd) h
  refine (listFlatMap (f := fun g v => g.2.zipIdx.map (port c (g, v))) polyN.range he).congr
    fun g => ?_
  unfold portTriples
  apply List.flatMap_congr
  intro v _
  apply List.ext_getElem (by simp)
  intro j hj hk
  have hj' : j < g.2.length := by simpa using hj
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add,
    List.getD_eq_getElem _ _ hj', port]

private theorem polyTriples : PolyRaw (fun g : Input => colorTriples g.1.length g.2) := by
  open PolyRaw in
    exact append (append (append
      (append (append (polyFree 0) (polyFree 1)) (polyFree 2))
      (append (append (polyGrid 0).1 (polyGrid 1).1) (polyGrid 2).1))
      (append (append (polyGrid 0).2 (polyGrid 1).2) (polyGrid 2).2))
      (append (append (polyPort 0) (polyPort 1)) (polyPort 2))

private def items (g : Input) := colorItems g.1.length g.2

private theorem polyTagged :
    PolyRaw (fun g : Input => tItems (radix g) (colorTriples g.1.length g.2)) := by
  let T := Input × ℕ × ℕ × ℕ
  have hq : PolyRaw (fun p : T => radix p.1) := fst.comp polyRadix.raw
  have hx : PolyRaw (fun p : T => p.2.1) := snd_fst
  have hy : PolyRaw (fun p : T => p.2.2.1) := snd.comp snd_fst
  have hz : PolyRaw (fun p : T => p.2.2.2) := snd.comp snd_snd
  exact listMap (f := fun (g : Input) (t : ℕ × ℕ × ℕ) => binVal (radix g) 64 t.2.2 t.2.1 t.1 1)
    polyTriples (raw_binVal hq (const 64) hz hy hx (const 1))

private theorem polyItems : PolyRaw items := by
  have q : PolyRaw (fun p : Input × ℕ => radix p.1) := fst.comp polyRadix.raw
  have cut : PolyRaw (fun p : Input × ℕ => 3 * p.1.1.length * p.1.2.length) :=
    fst.comp (natMul (natMul (const 3) polyN.raw) polyM.raw)
  have i : PolyRaw (fun p : Input × ℕ => p.2) := snd
  have k := natSub (natSub q (const 1)) i
  have zero : PolyRaw (fun _ : Input × ℕ => (0 : ℕ)) := const 0
  have block {f g : Input → ℕ → ℕ}
      (hf : PolyRaw (fun z : Input × ℕ => f z.1 z.2))
      (hg : PolyRaw (fun z : Input × ℕ => g z.1 z.2)) :
      PolyRaw (fun z : Input => (List.range (radix z)).flatMap fun j =>
        if j < 3 * z.1.length * z.2.length then [f z j, g z j] else [f z j, g z j, g z j]) :=
    listFlatMap (f := fun z j => if j < 3 * z.1.length * z.2.length then [f z j, g z j]
      else [f z j, g z j, g z j]) polyRadix.range
      (raw_if_lt i cut (cons hf (singleton hg)) (cons hf (cons hg (singleton hg))))
  have hx : PolyRaw (fun g : Input => xItems (radix g) (3 * g.1.length * g.2.length)) :=
    block (f := fun g i => binVal (radix g) 1 0 0 (radix g - 1 - i) 2)
      (g := fun g i => binVal (radix g) 1 0 0 (radix g - 1 - i) 1)
      (raw_binVal q (const 1) zero zero k (const 2)) (raw_binVal q (const 1) zero zero k (const 1))
  have hy : PolyRaw (fun g : Input => yItems (radix g) (3 * g.1.length * g.2.length)) :=
    block (f := fun g i => binVal (radix g) 4 0 (radix g - 1 - i) 0 2)
      (g := fun g i => binVal (radix g) 4 0 (radix g - 1 - i) 0 1)
      (raw_binVal q (const 4) zero k zero (const 2)) (raw_binVal q (const 4) zero k zero (const 1))
  have hz : PolyRaw (fun g : Input => zItems (radix g) (3 * g.1.length * g.2.length)) :=
    block (f := fun g i => binVal (radix g) 16 (radix g - 1 - i) 0 0 0)
      (g := fun g i => binVal (radix g) 16 (radix g - 1 - i) 0 0 2)
      (raw_binVal q (const 16) k zero zero zero) (raw_binVal q (const 16) k zero zero (const 2))
  exact ((hx.append hy).append hz).append polyTagged

private theorem split_table {m n : ℕ} (f : Fin (m + n) → ℕ) :
    List.ofFn f = List.ofFn (fun i => f (Fin.castAdd n i)) ++
      List.ofFn (fun j => f (Fin.natAdd m j)) := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases <;> simp

private theorem range_table (n : ℕ) (f : ℕ → ℕ) :
    (List.ofFn fun i : Fin n => f i.val) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intro i hi hj; simp

private theorem product_table (n d : ℕ) (f : ℕ → ℕ) :
    (List.ofFn fun j : Fin (n * d) => f (finProdFinEquiv.symm j).1.val) =
      (List.range n).flatMap fun i => List.replicate d (f i) := by
  rw [List.ofFn_mul]
  have key (i : Fin n) (j : Fin d) (h : i.val * d + j.val < n * d) :
      finProdFinEquiv.symm (⟨i.val * d + j.val, h⟩ : Fin (n * d)) = (i, j) := by
    apply finProdFinEquiv.symm_apply_eq.mpr
    apply Fin.ext
    change i.val * d + j.val = j.val + d * i.val
    ring
  simp only [key, List.ofFn_const]
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj; simp

private theorem root_table (p n d : ℕ) : rootList p n d =
    List.replicate (p + (n + d)) 0 ++ ((List.range n).map (fun i => p + i + 1) ++
      (List.range n).flatMap fun i => List.replicate d (p + i + 1)) := by
  unfold rootList
  rw [split_table, split_table (m := n) (n := n * d)]
  simp only [number, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply, parent, Option.map_none,
    Option.map_some, Option.getD_none, Option.getD_some, Equiv.trans_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
    List.ofFn_const]
  rw [range_table n (fun i => p + i + 1), product_table n d (fun i => p + i + 1)]

private theorem count_table (p B : ℕ) (as : List ℕ) :
    let n := as.length
    let d := reserve p n B
    counts (degrees p B as) =
      (List.replicate p (anchor p n B) ++ List.replicate (n + d) 0) ++
      (as.map (demand p n B) ++ List.replicate (n * d) (guardSize p n B)) := by
  intro n d
  unfold counts
  rw [split_table, split_table (m := p) (n := n + d), split_table (m := n) (n := n * d)]
  simp only [d, n, degrees, number, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_symm, Equiv.refl_apply, arity, List.ofFn_const]
  rw [List.ofFn_comp' as.get (demand p as.length B), List.ofFn_get]

-- Never expand an arbitrary binary count beyond the unary bound. On the image of
-- the packing reduction each item is at most the sum p * B, so the bound is inert.
private def capList (m : ℕ) (l : List ℕ) :=
  l.zipIdx.flatMap fun z => List.replicate (min m z.1) (z.2 + 1)

private theorem capList_eq {l : List ℕ} {m : ℕ} (h : ∀ t ∈ l, t ≤ m) :
    capList m l = attachLeaves l := by
  apply List.flatMap_congr
  rintro ⟨t, i⟩ he
  have hm : t ∈ l := List.zipIdx_map_fst 0 l ▸ List.mem_map_of_mem (f := Prod.fst) he
  simp [min_eq_right (h t hm)]

private theorem polyCap : PolyRaw (fun z : Bits × List ℕ => capList z.1.length z.2) := by
  have h : PolyRaw (fun z : Bits × ℕ => List.range (min z.1.length z.2)) := by
    have hn : PolyRaw (fun z : Bits × ℕ => min z.1.length z.2) :=
      (raw_if_lt (fst.comp PolyRaw.length) snd (fst.comp PolyRaw.length) snd).congr
        fun z => by split <;> omega
    apply PolyRaw.range hn Polynomial.X
    intro z
    simp only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list z.1
    omega
  refine PolyRaw.listFlatMapIdx (f := fun (z : Bits × List ℕ) (r : ℕ × ℕ) =>
    List.replicate (min z.1.length r.1) (r.2 + 1)) snd ?_
  have h' : PolyRaw (fun u : (Bits × List ℕ) × ℕ × ℕ =>
      List.range (min u.1.1.length u.2.1)) := (pair (fst.comp fst) snd_fst).comp h
  exact (listMap (f := fun u _ => u.2.2 + 1) h' (fst.comp (snd_snd.comp PolyRaw.succ))).congr
    fun _ => by simp

private def lim (p n B : ℕ) := anchor p n B + guardSize p n B + demand p n B (p * B)

private theorem count_le (p B : ℕ) (as : List ℕ) (hs : as.sum = p * B) :
    ∀ t ∈ counts (degrees p B as), t ≤ lim p as.length B := by
  rw [count_table]
  intro t ht
  simp only [List.mem_append, List.mem_replicate, List.mem_map] at ht
  unfold lim
  rcases ht with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨a, ha, rfl⟩ | ⟨_, rfl⟩))
  · omega
  · omega
  · have hle : a ≤ p * B := hs ▸ List.single_le_sum (fun x _ => Nat.zero_le x) a ha
    exact (Nat.mul_le_mul_left (scale p as.length) (Nat.add_le_add_left hle (B + 1))).trans
      (Nat.le_add_left _ _)
  · omega

private def rawTree (p B : ℕ) (as : List ℕ) :=
  let n := as.length
  let d := reserve p n B
  buildTree (p + (n + d) + 1) (rootList p n d ++
    capList (lim p n B) (counts (degrees p B as)))

section RawTree
variable {X : Type} [BitstringEncoding X] {P N D B : X → ℕ} {L : X → List ℕ}

private theorem polyRoot (hp : Unary P) (hn : Unary N) (hd : Unary D) :
    PolyRaw (fun x => rootList (P x) (N x) (D x)) := by
  have h : PolyRaw (fun z : X × ℕ => P z.1 + z.2 + 1) :=
    natAdd (natAdd (fst.comp hp.raw) snd) (const 1)
  have hd' : Unary (fun z : X × ℕ => D z.1) := fst.comp hd
  have hu := listMap (f := fun x i => P x + i + 1) hn.range h
  have hv := listFlatMap (f := fun x i => List.replicate (D x) (P x + i + 1)) hn.range (hd'.rep h)
  exact (((hp.add (hn.add hd)).rep (const 0)).append (hu.append hv)).congr fun _ =>
    (root_table ..).symm

private theorem polyBuild (hp : PolyRaw P) (hl : PolyRaw L) :
    PolyRaw (fun x => buildTree (P x) (L x)) :=
  pair ((hl.comp PolyRaw.length).comp PolyRaw.succ)
    (pair (PolyRaw.listMapIdx (f := fun _ z => (z.1, z.2 + 1)) hl
      (pair snd_fst (snd_snd.comp PolyRaw.succ))) hp)

private theorem polyRawTree (hp : Unary P) (hb : Unary B) (hl : PolyRaw L) :
    PolyRaw (fun x => rawTree (P x) (B x) (L x)) := by
  let N x := (L x).length
  let D x := reserve (P x) (N x) (B x)
  let F x := guardSize (P x) (N x) (B x)
  let A x := anchor (P x) (N x) (B x)
  have hn : Unary N := Unary.of_length hl
  have hs : Unary (fun x => scale (P x) (N x)) := (hp.add hn).add (.const 2)
  have hc := hs.mul (((Unary.const 5).mul hb).add (.const 4))
  have hf : Unary F := hc.add hs
  have ha : Unary A := ((Unary.const 2).mul (hn.mul hf)).add (.const 1)
  have hd : Unary D := ha.add hc
  have hlim : Unary (fun x => lim (P x) (N x) (B x)) :=
    (ha.add hf).add (hs.mul ((hb.add (.const 1)).add (hp.mul hb)))
  have ht : PolyRaw (fun x => (L x).map (demand (P x) (N x) (B x))) :=
    listMap (f := fun x => demand (P x) (N x) (B x)) hl
      (natMul (fst.comp hs.raw) (natAdd (fst.comp (hb.add (.const 1)).raw) snd))
  have hcounts : PolyRaw (fun x => counts (degrees (P x) (B x) (L x))) :=
    (((hp.rep ha.raw).append ((hn.add hd).rep (const 0))).append
      (ht.append ((hn.mul hd).rep hf.raw))).congr fun _ => (count_table ..).symm
  have hleaf := (pair hlim hcounts).comp polyCap
  refine polyBuild (((hp.add (hn.add hd)).add (.const 1)).raw)
    ((polyRoot hp hn hd).append ?_)
  exact hleaf.congr fun _ => by simp [N]

end RawTree

open StreamScan

-- The first unary run is the vertex count. Subsequent runs alternate between the two
-- endpoints. A bit of the first endpoint is framed once more than one of the second.
private def readGraphStep (s : Fin 3) (b : Bool) : Fin 3 × Bits :=
  if b then
    if s = 1 then (s, [true, true, true, true, true, true, true, false, true, true, true, false])
    else (s, [true, true, true, false, true, false])
  else if s = 1 then (2, [true, false]) else (1, [false])

private def unaryEdge (e : ℕ × ℕ) : Bits × Bits :=
  (List.replicate e.1 false, List.replicate e.2 false)

private theorem readGraphStep_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    scan readGraphStep (fun _ => []) 0 (encodeE n es) =
      bitEncode (List.replicate n false, es.map unaryEdge) := by
  have last (k : ℕ) (r : Bits) :
      scan readGraphStep (fun _ => []) 2 (List.replicate k true ++ false :: r) =
        delimit (bitEncode (List.replicate k false)) ++ scan readGraphStep (fun _ => []) 1 r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, scan, List.replicate_succ]
      exact congrArg ([true, true, true, false, true, false] ++ ·) ih
  have edge (u v : ℕ) (r : Bits) :
      scan readGraphStep (fun _ => []) 1 (List.replicate u true ++ false ::
        (List.replicate v true ++ false :: r)) =
          delimit (bitEncode (unaryEdge (u, v))) ++ scan readGraphStep (fun _ => []) 1 r := by
    induction u with
    | zero => exact congrArg ([true, false] ++ ·) (last v r)
    | succ u ih =>
      rw [List.replicate_succ, List.cons_append, scan]
      conv_rhs => unfold unaryEdge; dsimp only; rw [List.replicate_succ]
      exact congrArg
        ([true, true, true, true, true, true, true, false, true, true, true, false] ++ ·) ih
  have edges : scan readGraphStep (fun _ => []) 1 (edgeBits es) =
      bitEncode (es.map unaryEdge) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have he : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
          (List.replicate e.2 true ++ false :: edgeBits es) := by simp [edgeBits]
      rw [he, edge, ih]; rfl
  rw [encodeE_eq, PolyRaw.encode_pair]
  induction n with
  | zero => exact congrArg ([false] ++ ·) edges
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, List.replicate_succ]
    exact congrArg ([true, true, true, false, true, false] ++ ·) ih

private theorem readGraph : ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ n es,
    f (encodeE n es) = bitEncode (List.replicate n false, es) := by
  have h : PolyRaw (fun z : Bits × List (Bits × Bits) =>
      (z.1, z.2.map fun e => (e.1.length, e.2.length))) :=
    pair fst (listMap (f := fun _ (e : Bits × Bits) => (e.1.length, e.2.length)) snd
      (pair (snd_fst.comp PolyRaw.length) (snd_snd.comp PolyRaw.length)))
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f ∘ scan readGraphStep (fun _ => []) 0, (polyScan _ _ _).comp hf, fun n es => ?_⟩
  rw [Function.comp_apply, readGraphStep_eq, he]
  simp [List.map_map, Function.comp_def, unaryEdge]

-- Count occurrences in the intermediate 3-dimensional matching instance. Summing
-- arbitrary weights on the three coordinates lets us do all three counts together.
section Marginals

open Finset

private abbrev Triple := ℕ × ℕ × ℕ

private def score (f g h : ℕ → ℕ) (t : Triple) := f t.1 + g t.2.1 + h t.2.2

private def weightSum (f g h : ℕ → ℕ) (ts : List Triple) := (ts.map (score f g h)).sum

private theorem weight_append (f g h : ℕ → ℕ) (l r : List Triple) :
    weightSum f g h (l ++ r) = weightSum f g h l + weightSum f g h r := by
  simp [weightSum]

private theorem weight_range (f g h : ℕ → ℕ) (m : ℕ) (t : ℕ → Triple) :
    weightSum f g h ((List.range m).map t) = ∑ i ∈ range m, score f g h (t i) := by
  unfold weightSum
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

private theorem weight_grid (f g h : ℕ → ℕ) (n m : ℕ) (t : ℕ → ℕ → Triple) :
    weightSum f g h ((List.range n).flatMap fun v => (List.range m).map (t v)) =
      ∑ e ∈ range m, ∑ v ∈ range n, score f g h (t v e) := by
  rw [sum_comm]
  induction n with
  | zero => simp [weightSum]
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      weight_append, ih, weight_range, sum_range_succ]

private theorem rows_sum (m n : ℕ) (f : ℕ → ℕ) :
    (∑ e ∈ range m, ∑ v ∈ range n, f (e * n + v)) = ∑ j ∈ range (m * n), f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem rotate_sum (m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range m, f ((i + 1) % m)) = ∑ i ∈ range m, f i := by
  cases m with
  | zero => simp
  | succ k =>
    rw [sum_range_succ, sum_range_succ' f, Nat.mod_self]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hi))]

private theorem ports_sum {u w : ℕ} (hu : u < n) (hw : w < n) (hne : u ≠ w)
    (a b : ℕ) (F : ℕ → ℕ) :
    (∑ v ∈ range n, if v = u then a else if v = w then b else F (dummyRank u w v)) =
      a + b + ∑ j ∈ range (n - 2), F j := by
  let s := ((range n).erase u).erase w
  have hw' : w ∈ (range n).erase u := mem_erase.mpr ⟨hne.symm, mem_range.mpr hw⟩
  have hin : Set.InjOn (dummyRank u w) s := by
    intro i hi j hj h
    simp only [s, mem_coe, mem_erase, mem_range] at hi hj
    unfold dummyRank at h; split_ifs at h <;> omega
  have him : s.image (dummyRank u w) = range (n - 2) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
      simp only [s, mem_erase, mem_range] at hv
      rw [mem_range]; unfold dummyRank; split_ifs <;> omega
    · rw [card_image_of_injOn hin, card_range]
      unfold s; rw [card_erase_of_mem hw', card_erase_of_mem (mem_range.mpr hu), card_range]
      omega
  rw [← add_sum_erase _ _ (mem_range.mpr hu), ← add_sum_erase _ _ hw', ← him,
    sum_image hin, Nat.add_assoc]
  simp only [↓reduceIte, hne.symm]
  congr 2
  refine sum_congr rfl fun v hv => ?_
  simp only [s, mem_erase] at hv
  simp [hv.1, hv.2.1]

private def gridSum (n m c : ℕ) (f : ℕ → ℕ) :=
  ∑ e ∈ range m, ∑ v ∈ range n, f (3 * (e * n + v) + c)

private def blockSum (n m : ℕ) (f : ℕ → ℕ) :=
  ∑ e ∈ range m, ∑ i ∈ range (n + 1), f (3 * n * m + e * (n + 1) + i)

private def middleSum (n m c : ℕ) (f : ℕ → ℕ) :=
  ∑ e ∈ range m, let k := 3 * n * m + e * (n + 1)
                3 * f (k + c) + ∑ j ∈ range (n - 2), f (k + 3 + j)

private theorem split_three (hn : 3 ≤ n) (k : ℕ) (f : ℕ → ℕ) :
    (∑ v ∈ range (n + 1), f (k + v)) =
      f k + f (k + 1) + f (k + 2) + ∑ j ∈ range (n - 2), f (k + 3 + j) := by
  conv_lhs => rw [show n + 1 = 3 + (n - 2) by omega, sum_range_add]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, add_zero, Nat.add_assoc]

private def portScore (f g h : ℕ → ℕ) (n m c e u w v : ℕ) :=
  let k := 3 * n * m + e * (n + 1)
  let z := 3 * (e * n + v) + c
  if v = u then score f g h (k, k + c, z)
  else if v = w then score f g h (k + 1, k + c, z)
  else
    let j := k + 3 + dummyRank u w v
    score f g h (j, j, z)

private theorem portScore_sum (f g h : ℕ → ℕ) (n m c e u w : ℕ)
    (hn : 3 ≤ n) (hu : u < n) (hw : w < n) (hne : u ≠ w) :
    let k := 3 * n * m + e * (n + 1)
    score f g h (k + 2, k + c, k + n) + (∑ v ∈ range n, portScore f g h n m c e u w v) =
      (∑ i ∈ range (n + 1), f (k + i)) +
      (3 * g (k + c) + ∑ j ∈ range (n - 2), g (k + 3 + j)) + h (k + n) +
      ∑ v ∈ range n, h (3 * (e * n + v) + c) := by
  intro k
  have point (v : ℕ) : portScore f g h n m c e u w v =
      (if v = u then f k + g (k + c) else if v = w then f (k + 1) + g (k + c)
        else (fun j => f (k + 3 + j) + g (k + 3 + j)) (dummyRank u w v)) +
        h (3 * (e * n + v) + c) := by
    simp only [portScore, score, k]; split_ifs <;> rfl
  simp_rw [point]
  rw [sum_add_distrib, ports_sum hu hw hne _ _ (fun j => f (k + 3 + j) + g (k + 3 + j)),
    sum_add_distrib, split_three hn k f]
  unfold score; dsimp only; omega

private theorem layer_sum (f g h : ℕ → ℕ) (n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ)
    (hn : 3 ≤ n) (hw : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let m := es.length
    weightSum f g h (freeTriples n m c) + weightSum f g h (passTriples n m c) +
      weightSum f g h (absorbTriples n m c) + weightSum f g h (portTriples n es c) =
      2 * (gridSum n m c f + gridSum n m c g + gridSum n m c h) +
        blockSum n m f + middleSum n m c g + blockSum n m h := by
  intro m
  have hp : weightSum f g h (freeTriples n m c) + weightSum f g h (portTriples n es c) =
      blockSum n m f + middleSum n m c g +
      (∑ e ∈ range m, h (3 * n * m + e * (n + 1) + n)) + gridSum n m c h := by
    unfold freeTriples portTriples blockSum middleSum gridSum
    rw [weight_range, weight_grid, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    have hm : es.getD e (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ (mem_range.mp he)]; exact List.getElem_mem _
    obtain ⟨hx, hy, hxy⟩ := hw _ hm
    have aux := portScore_sum f g h n m c e _ _ hn hx hy hxy
    refine Eq.trans ?_ aux
    congr 1
    refine sum_congr rfl fun v _ => ?_
    dsimp only [portScore, m]; split_ifs <;> rfl
  have hr := rotate_sum m (fun e => ∑ v ∈ range n, g (3 * (e * n + v) + c))
  unfold passTriples absorbTriples
  rw [weight_grid, weight_grid]
  unfold gridSum blockSum at hp ⊢
  simp only [score, sum_range_succ (n := n), sum_add_distrib] at hp ⊢
  omega

private theorem grids (n m : ℕ) (f : ℕ → ℕ) :
    gridSum n m 0 f + gridSum n m 1 f + gridSum n m 2 f =
      ∑ i ∈ range (3 * n * m), f i := by
  have aux (c : ℕ) : gridSum n m c f = ∑ i ∈ range (m * n), f (3 * i + c) :=
    rows_sum m n (fun i => f (3 * i + c))
  rw [aux, aux, aux, ← sum_add_distrib, ← sum_add_distrib,
    show 3 * n * m = m * n * 3 by ring, ← rows_sum _ _ f]
  refine sum_congr rfl fun i _ => ?_
  simp [sum_range_succ, Nat.mul_comm 3 i]

private theorem middles (n m : ℕ) (hn : 3 ≤ n) (f : ℕ → ℕ) :
    middleSum n m 0 f + middleSum n m 1 f + middleSum n m 2 f = 3 * blockSum n m f := by
  unfold middleSum blockSum
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [split_three hn]
  simp only [add_zero]; omega

private theorem blocks (n m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (3 * n * m), f i) + blockSum n m f = ∑ i ∈ range ((4 * n + 1) * m), f i := by
  rw [show (4 * n + 1) * m = 3 * n * m + m * (n + 1) by ring, sum_range_add,
    ← rows_sum m (n + 1) (fun i => f (3 * n * m + i))]
  simp only [blockSum, Nat.add_assoc]

private theorem marginals (f g h : ℕ → ℕ) (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hw : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    weightSum f g h (colorTriples n es) +
      (∑ i ∈ range (3 * n * es.length), (f i + g i + h i)) =
      3 * ∑ i ∈ range ((4 * n + 1) * es.length), (f i + g i + h i) := by
  have h0 := layer_sum f g h n es 0 hn hw
  have h1 := layer_sum f g h n es 1 hn hw
  have h2 := layer_sum f g h n es 2 hn hw
  have hf := grids n es.length f
  have hg := grids n es.length g
  have hh := grids n es.length h
  have hm := middles n es.length hn g
  simp only [colorTriples, weight_append, sum_add_distrib, ← blocks]
  omega

private theorem count_score (a : List Triple) (i : ℕ) (k : Triple → ℕ)
    (f g h : ℕ → ℕ) (hh : ∀ t, score f g h t = if k t = i then 1 else 0) :
    (a.filter (fun t => decide (k t = i))).length = weightSum f g h a := by
  unfold weightSum
  induction a with
  | nil => rfl
  | cons t a ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons, hh, decide_eq_true_eq]
    split <;> simp [ih, Nat.add_comm]

private theorem triple_counts (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hw : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (i : ℕ) :
    let ts := colorTriples n es
    let v := if i < 3 * n * es.length then 2 else if i < (4 * n + 1) * es.length then 3 else 0
    (ts.filter (fun t => decide (t.1 = i))).length = v ∧
    (ts.filter (fun t => decide (t.2.1 = i))).length = v ∧
    (ts.filter (fun t => decide (t.2.2 = i))).length = v := by
  let u (x : ℕ) : ℕ := if x = i then 1 else 0
  let z : ℕ → ℕ := fun _ => 0
  have hx := marginals u z z n es hn hw
  have hy := marginals z u z n es hn hw
  have hz := marginals z z u n es hn hw
  have sums (m : ℕ) : ∑ j ∈ range m, u j = if i < m then 1 else 0 := by
    simp [u, sum_ite_eq']
  have hu : 3 * n * es.length ≤ (4 * n + 1) * es.length := Nat.mul_le_mul_right _ (by omega)
  dsimp only
  rw [count_score _ i (fun t => t.1) u z z (by intro t; simp [score, z, u]),
    count_score _ i (fun t => t.2.1) z u z (by intro t; simp [score, z, u]),
    count_score _ i (fun t => t.2.2) z z u (by intro t; simp [score, z, u])]
  simp only [z, add_zero, zero_add, sums] at hx hy hz
  unfold z
  split_ifs at hx hy hz ⊢ <;> omega

private theorem triple_length (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hw : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (colorTriples n es).length = (9 * n + 3) * es.length := by
  have he := marginals (fun _ => 1) (fun _ => 0) (fun _ => 0) n es hn hw
  have hs : score (fun _ => 1) (fun _ => 0) (fun _ => 0) = fun _ => 1 := rfl
  simp [weightSum, hs] at he
  nlinarith

private theorem triple_bounds (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hw : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ t ∈ colorTriples n es, t.1 < (4 * n + 1) * es.length ∧
      t.2.1 < (4 * n + 1) * es.length ∧ t.2.2 < (4 * n + 1) * es.length := by
  intro t ht
  have hb (k : Triple → ℕ) (hz : ∀ i, (4 * n + 1) * es.length ≤ i →
      ((colorTriples n es).filter fun r => decide (k r = i)).length = 0) :
      k t < (4 * n + 1) * es.length := by
    by_contra! ha
    have hm := hz (k t) ha
    exact (List.ne_nil_of_mem (List.mem_filter.mpr ⟨ht, decide_eq_true rfl⟩))
      (List.length_eq_zero_iff.mp hm)
  refine ⟨hb (fun r => r.1) ?_, hb (fun r => r.2.1) ?_, hb (fun r => r.2.2) ?_⟩
  all_goals
    intro i hi
    have h := triple_counts n es hn hw i
    have hc : 3 * n * es.length ≤ i := (Nat.mul_le_mul_right _ (by omega)).trans hi
    simp only [ite_eq_right (not_lt.mpr hi), ite_eq_right (not_lt.mpr hc)] at h
    first | exact h.1 | exact h.2.1 | exact h.2.2

end Marginals

private theorem packing_source (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hw : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let g : Input := (List.replicate n false, es)
    let as := colorItems n es
    as.length = 4 * bins g ∧ as.sum = bins g * binTarget (radix g) ∧
      (col3Dec (encodeE n es) ↔ ExactFourBin (bins g) (binTarget (radix g)) as) := by
  simp only [bins, radix, List.length_replicate]
  let q := (4 * n + 1) * es.length
  let t := 3 * n * es.length
  let r := (9 * n + 3) * es.length
  have hq : 1 ≤ q := by unfold q; nlinarith
  have ht : t ≤ q := by unfold t q; nlinarith
  have hr : (colorTriples n es).length = r := triple_length n es hn hw
  have hlen : (colorTriples n es).length = 3 * q - t := by
    have : 3 * q = r + t := by unfold q t r; ring
    omega
  have hbounds := triple_bounds n es hn hw
  have mult (i : ℕ) (hi : i < (4 * n + 1) * es.length) :
      let ts := colorTriples n es
      let v := if i < 3 * n * es.length then 2 else 3
      (ts.filter (fun t => decide (t.1 = i))).length = v ∧
      (ts.filter (fun t => decide (t.2.1 = i))).length = v ∧
      (ts.filter (fun t => decide (t.2.2 = i))).length = v := by
    simpa only [ite_eq_left hi] using triple_counts n es hn hw i
  have hx := fun i hi => (mult i hi).1
  have hy := fun i hi => (mult i hi).2.1
  have hz := fun i hi => (mult i hi).2.2
  have hl := (fourBinItems_length_and_pos q t _ hq ht hlen).1
  have hs := fourBinItems_sum q t _ hq ht hlen hbounds hx hy hz
  have hi := threeDM_iff_exactFourBin q t (colorTriples n es) hq hbounds hx hy hz
  rw [hr] at hl hs hi
  refine ⟨hl, hs, ?_⟩
  rw [col3Dec_encodeE_eq_true]
  exact (and_iff_right (fun e h => ⟨(hw e h).1, (hw e h).2.1⟩)).trans
    ((colorable_iff_threeDM n es hn hm hw).trans hi)

private theorem encode_tree_poly :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ (n : ℕ) (es : List (ℕ × ℕ)),
      3 ≤ n → 1 ≤ es.length → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      f (encodeE n es) = bitEncode (target (List.replicate n false, es)) := by
  obtain ⟨get, hg, hget⟩ := readGraph
  obtain ⟨write, hw, hout⟩ := polyRawTree polyBins polyB polyItems
  refine ⟨write ∘ get, hg.comp hw, fun n es hn hm he => ?_⟩
  rw [Function.comp_apply, hget, hout]
  let g : Input := (List.replicate n false, es)
  have hs : (items g).sum = bins g * binTarget (radix g) := by
    unfold items
    rw [show g.1.length = n from List.length_replicate]
    exact (packing_source n es hn hm he).2.1
  change bitEncode (rawTree (bins g) (binTarget (radix g)) (items g)) = bitEncode (target g)
  dsimp only [rawTree]
  rw [capList_eq (count_le _ _ _ hs)]
  rfl

/-- **SAT reduces to HARMONIOUS COLORING OF TREES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Edwards and McDiarmid (1995). -/
public theorem satDec_polyManyOneRed_harmoniousColoringTrees :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec harmoniousColoringTreesDec := by
  obtain ⟨f, hf, he⟩ := encode_tree_poly
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  have good : ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
    unfold reduceCol
    split
    · rename_i φ _
      have hg := colGood_colSt φ
      refine ⟨_, _, rfl, hg.three_le, ?_, fun e h => hg.em_lt e (List.mem_reverse.mp h)⟩
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_reverse.mpr hg.palette.1))
    · exact ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl,
        by decide, by decide, by decide⟩
  obtain ⟨n, es, hx, hn, hm, hw⟩ := good
  obtain ⟨hl, hs, hi⟩ := packing_source n es hn hm hw
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, he n es hn hm hw, Bool.eq_iff_iff]
  simp only [harmoniousColoringTreesDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [hi]
  let g : Input := (List.replicate n false, es)
  let as := colorItems n es
  have ht : target g = instanceOf (degrees (bins g) (binTarget (radix g)) as) := by
    exact congrArg (fun t => instanceOf (degrees (bins g) (binTarget (radix g))
      (colorItems t es))) (List.length_replicate (n := n) (a := false))
  rw [ht, and_iff_right (tree_spec _).1, (tree_spec _).2]
  exact ⟨colour_of_packing _ _ _, packing_of_colour _ _ _ hl hs⟩

end MetaMathlibExt.Complexity.NPComplete.HarmoniousColoringTrees
