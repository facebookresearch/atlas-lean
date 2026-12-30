/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KFlowAndCompression.Layers
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-!
# Fixed subset-sum weights for three colors

There is one digit per vertex and one per ordered pair and color. The weights are
independent of the edges. An edge lowers its three targets from two to one, so both
endpoints cannot have the same color. Two slack weights per pair and color fill the
remaining space. A separate top digit keeps the binary target encoding canonical.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel

open Finset MetaMathlibExt.BitstringEncoding

/-- Coordinates shared by all graphs with endpoints below `B`. -/
abbrev Coord (B : ℕ) := Fin B ⊕ ((Fin B × Fin B) × Fin 3)

private abbrev Item (B : ℕ) := Option ((Fin B × Fin 3) ⊕ (((Fin B × Fin B) × Fin 3) × Bool))

variable {B : ℕ}

/-- Order of the low digits, also supplied to the target encoder. -/
noncomputable def order (B : ℕ) := List.ofFn (Fintype.equivFin (Coord B)).symm

private noncomputable def slots (B : ℕ) := (order B).map some ++ [none]

private theorem all_slots (d : Option (Coord B)) : d ∈ slots B := by
  cases d with
  | none => simp [slots]
  | some d =>
    have he : d ∈ order B := List.mem_ofFn.mpr ⟨Fintype.equivFin _ d, Equiv.symm_apply_apply _ _⟩
    exact List.mem_append_left _ (List.mem_map_of_mem he)

private noncomputable def pack (f : Option (Coord B) → ℕ) : ℕ :=
  Nat.ofDigits 8 ((slots B).map f)

private theorem pack_inj {f g : Option (Coord B) → ℕ} (hf : ∀ d, f d < 8) (hg : ∀ d, g d < 8)
    (he : pack f = pack g) : f = g := by
  have eq := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 8) (by simp :
    ((slots B).map f).length = ((slots B).map g).length) (by simpa using fun d _ => hf d)
    (by simpa using fun d _ => hg d) he
  exact funext fun d => List.map_inj_left.mp eq d (all_slots d)

private theorem pack_small {f : Option (Coord B) → ℕ} (hf : ∀ d, f d < 8) :
    (bitEncode (pack f)).length ≤ 3 * ((order B).length + 1) := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode, Nat.size_le, pow_mul]
  have h := Nat.ofDigits_lt_base_pow_length (l := (slots B).map f) (by decide : 1 < 8)
    (by simpa using fun d _ => hf d)
  simpa [pack, slots] using h

private def entry : Item B → Option (Coord B) → ℕ
  | none, none => 1
  | some (.inl (v,_)), some (.inl u) => if v = u then 1 else 0
  | some (.inl v), some (.inr p) =>
      (if v = (p.1.1,p.2) then 1 else 0) + (if v = (p.1.2,p.2) then 1 else 0)
  | some (.inr q), some (.inr p) => if q.1 = p then 1 else 0
  | _, _ => 0

private def column (s : Item B → Bool) (d : Option (Coord B)) :=
  ∑ i, (s i).toNat * entry i d

private theorem vertex (s : Item B → Bool) (v : Fin B) :
    column s (some (.inl v)) = ∑ c : Fin 3, (s (some (.inl (v,c)))).toNat := by
  simp only [column, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, entry,
    mul_ite, mul_one, mul_zero, sum_const_zero, zero_add, add_zero]
  rw [sum_comm]
  simp

private theorem pair (s : Item B → Bool) (p : (Fin B × Fin B) × Fin 3) :
    column s (some (.inr p)) = (s (some (.inl (p.1.1,p.2)))).toNat +
      (s (some (.inl (p.1.2,p.2)))).toNat + (s (some (.inr (p,false)))).toNat +
      (s (some (.inr (p,true)))).toNat := by
  simp only [column, Fintype.sum_option, Fintype.sum_sum_type, entry, mul_zero, zero_add,
    mul_add, mul_ite, mul_one, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte]
  omega

private theorem top (s : Item B → Bool) : column s none = (s none).toNat := by
  simp [column, Fintype.sum_option, entry]

private theorem no_carry (s : Item B → Bool) (d : Option (Coord B)) : column s d < 8 := by
  have ht (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  rcases d with _ | (v | p)
  · rw [top]; exact (ht _).trans_lt (by decide)
  · rw [vertex]
    exact lt_of_le_of_lt (sum_le_sum (fun _ _ => ht _)) (by simp)
  · rw [pair]
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _))
      (ht _)) (by decide)

private theorem sum_pack (s : Item B → Bool) :
    (∑ i, (s i).toNat * pack (entry i)) = pack (column s) := by
  unfold pack
  generalize slots B = l
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, mul_add, sum_add_distrib]
    rw [← ih, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

private noncomputable def weight (i : Item B) := pack (entry i)

/-- Common list of positive weights, one per item, including both copies of each slack. -/
private noncomputable def weights (B : ℕ) :=
  List.ofFn fun i => weight ((Fintype.equivFin (Item B)).symm i)

private theorem pick_iff {z : ℕ} :
    Attained (weights B) z ↔ ∃ s : Item B → Bool, pack (column s) = z := by
  let e := Fintype.equivFin (Item B)
  let g := fun j : Fin (Fintype.card (Item B)) => weight (e.symm j)
  let a := finCongr (List.length_ofFn (f := g))
  have he (i : Fin (List.ofFn g).length) : (List.ofFn g).get i = weight (e.symm (a i)) := by
    rw [List.get_eq_getElem, List.getElem_ofFn]; rfl
  let f := a.trans e.symm
  have sum (s : Item B → Bool) :
      (∑ i, (s (f i)).toNat * (List.ofFn g).get i) = pack (column s) := by
    rw [← sum_pack, ← Equiv.sum_comp f]
    exact sum_congr rfl fun i _ => by rw [he]; rfl
  change Attained (List.ofFn g) z ↔ _
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨fun i => decide (f.symm i ∈ S), ?_⟩
    rw [← sum]
    simp [Bool.toNat, ite_mul]
  · rintro ⟨s, rfl⟩
    refine ⟨univ.filter (fun i => s (f i)), ?_⟩
    rw [← sum, sum_filter]
    simp [Bool.toNat, ite_mul]

/-- One unit per vertex, one unit per edge and color, and two per nonedge and color. -/
def demand (E : List (ℕ × ℕ)) : Coord B → ℕ
  | .inl _ => 1
  | .inr ((u,v),_) => if (u.val,v.val) ∈ E then 1 else 2

/-- Target word, with a single high unit following the graph-dependent digits. -/
noncomputable def goal (B : ℕ) (E : List (ℕ × ℕ)) : ℕ :=
  Nat.ofDigits 8 ((order B).map (demand E) ++ [1])

private def rhs (E : List (ℕ × ℕ)) : Option (Coord B) → ℕ
  | none => 1
  | some d => demand E d

private theorem rhs_eq (E : List (ℕ × ℕ)) : pack (rhs (B := B) E) = goal B E := by
  simp [pack, slots, goal, Function.comp_def, rhs]

private theorem constraint (x y b : Bool) :
    (∃ a d : Bool, x.toNat + y.toNat + a.toNat + d.toNat = if b then 1 else 2) ↔
      ¬(b = true ∧ x = true ∧ y = true) := by
  cases x <;> cases y <;> cases b <;> decide

private theorem target_iff (E : List (ℕ × ℕ)) : Attained (weights B) (goal B E) ↔
    ∃ f : Fin B → Fin 3, ∀ u v, (u.val,v.val) ∈ E → f u ≠ f v := by
  rw [pick_iff, ← rhs_eq]
  constructor
  · rintro ⟨s, hs⟩
    have hd (d : Option (Coord B)) : rhs E d < 8 := by
      rcases d with _ | (v | ⟨⟨i,j⟩,c⟩)
      · exact (by decide : 1 < 8)
      · exact (by decide : 1 < 8)
      · simp only [rhs, demand]
        split <;> decide
    have hc := pack_inj (no_carry s) hd hs
    have hv (v : Fin B) : ∃ a : Fin 3, s (some (.inl (v,a))) = true := by
      have h : (∑ a : Fin 3, (s (some (.inl (v,a)))).toNat) = 1 :=
        (vertex s v).symm.trans (congrFun hc _)
      by_contra! hn
      simp [hn] at h
    choose f hf using hv
    refine ⟨f, fun u v he huv => ?_⟩
    let q := ((u,v), f u)
    have h := (pair s q).symm.trans (congrFun hc _)
    have hh : s (some (.inl (v,f u))) = true := huv.symm ▸ hf v
    simp [rhs, demand, q, he, hf u, hh] at h
    omega
  · rintro ⟨f, hf⟩
    let x (v : Fin B) (a : Fin 3) := decide (f v = a)
    have slack (p : (Fin B × Fin B) × Fin 3) : ∃ a d : Bool,
        (x p.1.1 p.2).toNat + (x p.1.2 p.2).toNat + a.toNat + d.toNat = demand E (.inr p) := by
      rcases p with ⟨⟨u,v⟩, c⟩
      simpa [x, demand] using (constraint (x u c) (x v c) (decide ((u.val,v.val) ∈ E))).mpr
        (by
          simp only [x, decide_eq_true_eq]
          exact fun ⟨he, h₁, h₂⟩ => hf u v he (h₁.trans h₂.symm))
    choose a d hd using slack
    let s : Item B → Bool
      | none => true
      | some (.inl (v,c)) => x v c
      | some (.inr (p,b)) => if b then d p else a p
    refine ⟨s, congrArg pack (funext fun r => ?_)⟩
    rcases r with _ | (v | p)
    · exact top s
    · rw [vertex]; simp [s, x, rhs, demand, Bool.toNat]
    · rw [pair]; exact hd p

private theorem small_entry (i : Item B) (d) : entry i d < 8 := by
  rcases i with _ | (⟨v,c⟩ | ⟨p,b⟩) <;> rcases d with _ | (w | q) <;>
    simp only [entry] <;> (try split_ifs) <;> decide

private theorem weight_pos (i : Item B) : 0 < weight i := by
  have hzero : pack (fun _ : Option (Coord B) => 0) = 0 := by
    unfold pack
    generalize slots B = l
    simp
  refine Nat.pos_of_ne_zero fun h => ?_
  have he := pack_inj (small_entry i) (fun _ => by decide) (h.trans hzero.symm)
  rcases i with _ | (⟨v,c⟩ | ⟨p,b⟩)
  · simpa [entry] using congrFun he none
  · simpa [entry] using congrFun he (some (.inl v))
  · simpa [entry] using congrFun he (some (.inr p))

/-- `B + 3 B²` coordinates suffice for graphs with all endpoints below `B`. -/
theorem order_length (B : ℕ) : (order B).length = B + B * B * 3 := by
  simp [order, Coord]

/-- One nonempty list of positive weights realizes three-colorability of every edge list
on `B` vertices, with bounds on the number of weights and binary length of their sum. -/
theorem fixed_weights (B : ℕ) : ∃ W : List ℕ, W ≠ [] ∧ (∀ w ∈ W, 0 < w) ∧
    W.length = B * 3 + B * B * 3 * 2 + 1 ∧
    (bitEncode W.sum).length ≤ 3 * ((order B).length + 1) ∧
    ∀ E, Attained W (goal B E) ↔ ∃ f : Fin B → Fin 3,
      ∀ u v, (u.val,v.val) ∈ E → f u ≠ f v := by
  have hl : (weights B).length = B * 3 + B * B * 3 * 2 + 1 := by
    rw [weights, List.length_ofFn]
    simp [Item]
  refine ⟨weights B, List.length_pos_iff.mp (by omega), ?_, hl, ?_, target_iff⟩
  · intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact weight_pos _
  · have he : (weights B).sum = pack (column (fun _ : Item B => true)) := by
      rw [weights, List.sum_ofFn, ← sum_pack]
      simp only [Bool.toNat_true, one_mul]
      exact Equiv.sum_comp (Fintype.equivFin (Item B)).symm weight
    rw [he]
    exact pack_small (no_carry _)

end Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel
