/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Streets

/-!
# Enumerating the incidence cables by cell

Each cell contributes four binary arms per switch and one arm for
each enabled occurrence. Counting the passages and receiving sectors
in this enumeration recovers the translated plan with the markers
removed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets

open Lanes Positions Schedule Incidence Arm

variable {m k : ℕ} {b : List Bool}

/-- Enumerate the slots using the inverse of `numbering : Slot ≃ Fin 107`. -/
instance instFintypeSlot : Fintype Slot := Fintype.ofEquiv (Fin 107) numbering.symm

/-- Indices for the arms contributed by one cell. -/
abbrev Token (a : Mode) := (Place × Fin 4) ⊕ {l : Slot // enabled a (code l)}

/-- Four binary arms in rotational order at a position. -/
def cardinal (b : List Bool) (x : Index m k) (j : Fin 4) : Line m k b :=
  if j = 0 then innerOut x else if j = 1 then outerOut x else
    if j = 2 then outerIn x else innerIn x

/-- The incidence associated to a local arm index. -/
noncomputable def lineAt (b : List Bool) (u : Positions.Box m k) :
    Token (flags b u) → Line m k b
  | .inl (x, i) => cardinal b (u, x) i
  | .inr ⟨l, h⟩ => spoke b ⟨(u, l), (enabled_iff b u l).mp h⟩

private theorem four (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j
  decide

/-- The cable at binary index `j` is the placed binary cable. -/
theorem cardinal_route (b : List Bool) (x : Index m k) (j : Fin 4) :
    route (cardinal b x j) = ring b x j := by
  rcases four j with rfl | rfl | rfl | rfl <;> rfl

/-- The local arm belonging to a scheduled occurrence. -/
def localSpoke (b : List Bool) (a : Occ m k) :
    Σ u : Positions.Box m k, Token (flags b u) :=
  ⟨a.val.1, .inr ⟨a.val.2, (enabled_iff b _ _).mpr a.property⟩⟩

/-- Cell indices and local arms enumerate all incidences exactly once. -/
noncomputable def lines (m k : ℕ) (b : List Bool) :
    (Σ u : Positions.Box m k, Token (flags b u)) ≃ Line m k b where
  toFun x := lineAt b x.1 x.2
  invFun
    | innerOut x => ⟨x.1, .inl (x.2, 0)⟩
    | outerOut x => ⟨x.1, .inl (x.2, 1)⟩
    | clause x => localSpoke b ((seatEquiv b).symm x)
    | outerIn x => ⟨x.1, .inl (x.2, 2)⟩
    | innerIn x => ⟨x.1, .inl (x.2, 3)⟩
  left_inv := by
    rintro ⟨u, ⟨p, j⟩ | ⟨l, h⟩⟩
    · rcases four j with rfl | rfl | rfl | rfl <;> rfl
    · simp only [lineAt, spoke, Equiv.symm_apply_apply]
      rfl
  right_inv := by
    rintro (x | x | x | x | x) <;> try rfl
    exact congrArg clause ((seatEquiv b).apply_symm_apply x)

/-- By `Equiv.sum_comp` and `Fintype.sum_sigma`, sum a function on
incidences first over the cells and then over the local indices. -/
theorem sum_lines {M : Type} [AddCommMonoid M] (f : Line m k b → M) :
    ∑ e, f e = ∑ u : Positions.Box m k, ∑ i : Token (flags b u), f (lineAt b u i) := by
  rw [← Equiv.sum_comp (lines m k b) f, Fintype.sum_sigma]
  rfl

/-- Convert a concatenation over a list without repeats to a sum
of multisets using `List.sum_toFinset`. -/
theorem flat_sum {α β : Type} [DecidableEq α] (l : List α) (h : l.Nodup)
    (f : α → List β) :
    (↑(l.flatMap f) : Multiset β) = ∑ x ∈ l.toFinset, (↑(f x) : Multiset β) := by
  rw [List.sum_toFinset _ h]
  exact (Multiset.coe_bind l f).symm

private theorem pos_sum {α : Type} (f : Place → List α) :
    (↑(allPositions.flatMap f) : Multiset α) = ∑ p, (↑(f p) : Multiset α) := by
  have hb : bits.Nodup := by decide +kernel
  have hu : bits.toFinset = Finset.univ := by
    ext i
    cases i <;> decide +kernel
  rw [allPositions, List.flatMap_assoc, flat_sum bits hb, hu, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.flatMap_map, flat_sum _ (List.nodup_finRange _)]
  simp

/-- The list of all enabled clause slots. -/
def usedSlots (a : Mode) :=
  (List.finRange 99).map Slot.body ++ sides.filter fun l => enabled a (code l)

private theorem slot_sum (a : Mode) {α : Type} (f : Slot → List α) :
    (↑((usedSlots a).flatMap f) : Multiset α) =
      ∑ l : {l // enabled a (code l)}, (↑(f l.val) : Multiset α) := by
  have hn : (usedSlots a).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map (fun _ _ => Slot.body.inj),
      (by decide +kernel : sides.Nodup).filter _, ?_⟩
    intro x hx y hy e
    subst y
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    have := (List.mem_filter.mp hy).1
    simp [sides] at this
  rw [flat_sum _ hn]
  refine Finset.sum_subtype _ ?_ (fun x => (↑(f x) : Multiset α))
  rintro (i | t | t | t | t)
  · simp [usedSlots, enabled, Schedule.code, i.isLt]
  all_goals cases t <;> simp [usedSlots, sides]

/-- A single marker at each position of the global array. -/
def mark (x : Index m k) : Stamp := slide (offset x.1) (marker x.2)

private theorem split_plan (a : Mode) :
    plan a = skeleton ++ (usedSlots a).flatMap (fun l => tailStamps (border a l)) := by
  rw [plan, List.append_assoc, usedSlots, List.flatMap_append, List.flatMap_map]
  rfl

private theorem binary_sum (u : Positions.Box m k) (b : List Bool) :
    (↑(skeleton.map (slide (offset u))) : Multiset Stamp) =
      (∑ p, ({mark (u, p)} : Multiset Stamp)) +
        ∑ q : Place × Fin 4, (↑(tailStamps (route (lineAt b u (.inl q)))) : Multiset Stamp) := by
  rw [skeleton, List.map_flatMap, pos_sum, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have cons (x : Stamp) (l : List Stamp) : (↑(x :: l) : Multiset Stamp) = {x} + ↑l := rfl
  rw [List.map_cons, List.map_flatMap, cons, flat_sum _ (List.nodup_finRange _)]
  have hr : (List.finRange 4).toFinset = Finset.univ := by ext; simp
  rw [hr]
  apply congrArg (({mark (u, p)} : Multiset Stamp) + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [lineAt, cardinal_route, ring, tail_shift]
  rfl

private theorem cell_sum (u : Positions.Box m k) (b : List Bool) :
    (↑(plan (flags b u)) : Multiset Stamp).map (slide (offset u)) =
      (∑ p, ({mark (u, p)} : Multiset Stamp)) +
        ∑ t : Token (flags b u), (↑(tailStamps (route (lineAt b u t))) : Multiset Stamp) := by
  rw [Multiset.map_coe, split_plan, List.map_append, ← Multiset.coe_add, binary_sum u b,
    List.map_flatMap, slot_sum, Fintype.sum_sum_type, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  apply Finset.sum_congr rfl
  intro i _
  rw [lineAt, spoke_link, link, tail_shift]

/-- The global plan counts every binary switch marker once and all
the non-source shares of each incidence once. -/
theorem city_count (m k : ℕ) (b : List Bool) :
    city m k b = (∑ x : Index m k, ({mark x} : Multiset Stamp)) +
      ∑ e : Line m k b, (↑(tailStamps (route e)) : Multiset Stamp) := by
  rw [Fintype.sum_prod_type, city, sum_lines, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => cell_sum u b

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Streets
