/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Blocks
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Costs
public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Runs

/-!
# Encoding a family of paths as a tour instance

The encoder can enumerate the diamonds tile by tile. The proof numbers them
along directed paths. Coverage and a count suffice to reconcile the orders,
since the distance certificate already separates different centers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm GeometricTravelingSalesman BitstringEncoding

@[expose] public section

/-- A contact specification: equality for an edge, strict separation otherwise. -/
def Contact (x y : Diamond) (edge : Prop) : Prop :=
  (edge → x.Tight y) ∧ (¬edge → x.Far y)

/-- Exchanging the centers preserves a contact specification. -/
theorem Contact.symm {x y : Diamond} {E : Prop} (h : Contact x y E) : Contact y x E := by
  unfold Contact Diamond.Tight Diamond.Far rectilinearDist at *
  constructor
  · intro he
    have := h.1 he
    omega
  · intro he
    have := h.2 he
    omega

/-- Encode a center at twice its template coordinates as differences of naturals. -/
def site (x : Diamond) : (ℕ × ℕ) × ℕ × ℕ :=
  ((2 * x.pos.1.toNat, 2 * (-x.pos.1).toNat), (2 * x.pos.2.toNat, 2 * (-x.pos.2).toNat))

/-- The tour instance on the doubled centers, with budget twice the sum of radii. -/
def cloud (l : List Diamond) : GeometricTravelingSalesmanInstance :=
  (l.map site, 2 * (l.map Diamond.rad).sum)

end

private theorem dist_site (x y : Diamond) :
    rectilinearDist (point (site x)) (point (site y)) = 2 * rectilinearDist x.pos y.pos := by
  have he (z : Diamond) : point (site z) = (2 * z.pos.1, 2 * z.pos.2) := by
    simp [point, site, toInt, Prod.ext_iff]
    omega
  rw [he, he]
  simp [rectilinearDist, ← mul_sub, Int.natAbs_mul, Nat.mul_add]

namespace Block

variable {K : Type*} {n : K → ℕ}

/-- The undirected version of the steps within blocks and across their exits. -/
@[expose] public def Adj (edge : K → K → Prop) (x y : Index n) : Prop :=
  Next edge x y ∨ Next edge y x

/-- Suppose a nonempty finite family of blocks has length at least three per
block. Assign each offset a positive-radius diamond. For distinct offsets, the
contacts must be precisely the undirected steps within blocks and across the
exits `i` to `q i` or `q (w i)`. A list containing all the diamonds with length
equal to the sum of block lengths then encodes a yes-instance exactly when
some permutation `a` fixing or advancing each block by `w` makes `a * q` a single
cycle. This uses `feasible_iff_tight_cycle` and `Block.tour_iff`. -/
public theorem cloud_iff [Fintype K] [Nonempty K] (h : ∀ i, 3 ≤ n i) (q w : Perm K)
    (f : Index n → Diamond) (hr : ∀ i, 0 < (f i).rad)
    (hc : ∀ i j, i ≠ j → Contact (f i) (f j) (Adj (fun a b => b = q a ∨ b = q (w a)) i j))
    (l : List Diamond) (hl : l.length = ∑ i, n i) (hm : ∀ i, f i ∈ l) :
    rectilinearTravelingSalesmanDec (bitEncode (cloud l)) = true ↔
      ∃ a : Perm K, (∀ i, a i = i ∨ a i = w i) ∧ (a * q).IsCycleOn Set.univ := by
  let R := fun a b => b = q a ∨ b = q (w a)
  have spec (i j : Index n) (hne : i ≠ j) :
      (f i).rad + (f j).rad ≤ 2 * rectilinearDist (f i).pos (f j).pos ∧
      ((f i).Tight (f j) ↔ Adj R i j) := by
    have hh := hc i j hne
    by_cases he : Adj R i j
    · exact ⟨(hh.1 he).ge, iff_of_true (hh.1 he) he⟩
    · have hf := hh.2 he
      exact ⟨hf.le, iff_of_false (ne_of_gt hf) he⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hs := (spec i j hne).1
    simp [hij, rectilinearDist] at hs
    have := hr j
    omega
  choose t ht using fun i => List.mem_iff_get.mp (hm i)
  have hb : Function.Bijective t := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j he => hf (by rw [← ht, ← ht, he]), by
      simp [Index, Fintype.card_sigma, hl]⟩
  let P := l.map site
  let a : Fin l.length ≃ Fin P.length := finCongr (List.length_map site).symm
  let e := (Equiv.ofBijective t hb).trans a
  let r (i : Fin P.length) := (l.get (a.symm i)).rad
  have hrad (i) : r (e i) = (f i).rad := by
    change (l.get (a.symm (a (t i)))).rad = _
    rw [a.symm_apply_apply, ht]
  have hpoint (i) : P.get (e i) = site (f i) := by
    simp only [P, List.get_eq_getElem, List.getElem_map]
    exact congrArg site (ht i)
  have hdist (i j) : rectilinearDist (point (P.get (e i))) (point (P.get (e j))) =
      2 * rectilinearDist (f i).pos (f j).pos := by rw [hpoint, hpoint, dist_site]
  have hp (i) : 0 < r i := by
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [hrad]
    exact hr i
  have hs (i j) (hne : i ≠ j) :
      r i + r j ≤ rectilinearDist (point (P.get i)) (point (P.get j)) := by
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hdist, hrad, hrad]
    exact (spec i j (fun he => hne (congrArg e he))).1
  have hn : 3 ≤ P.length := by
    obtain ⟨k⟩ := ‹Nonempty K›
    rw [show P.length = l.length from List.length_map site, hl]
    exact (h k).trans (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hw : WellFormed (P, 2 * ∑ i, r i) := by
    refine ⟨by dsimp; omega, List.nodup_iff_injective_getElem.mpr ?_, ?_⟩
    · intro i j he
      simp only [List.getElem_map] at he
      have he' : point (P.get ⟨i.val, by simpa using i.isLt⟩) =
          point (P.get ⟨j.val, by simpa using j.isLt⟩) := he
      by_contra hne
      have hle := hs _ _ (show (⟨i.val, by simpa using i.isLt⟩ : Fin P.length) ≠
        ⟨j.val, by simpa using j.isLt⟩ from
          fun he => hne (Fin.ext (congrArg (Fin.val (n := P.length)) he)))
      rw [he'] at hle
      have := hp ⟨j.val, by simpa using j.isLt⟩
      simp [rectilinearDist] at hle
      omega
    · exact Nat.mul_pos (by decide) (Finset.sum_pos (fun i _ => hp i)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  have hsum : (l.map Diamond.rad).sum = ∑ i, r i := by
    rw [← Equiv.sum_comp a r, ← Fin.sum_univ_fun_getElem]
    simp [r]
  simp only [rectilinearTravelingSalesmanDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [show cloud l = (P, 2 * ∑ i, r i) by rw [← hsum]; rfl, and_iff_right hw,
    feasible_iff_tight_cycle P (by omega) r hs]
  let D (i j) := Next R (e.symm i) (e.symm j)
  rw [← tour_iff h q w e D (by intro i j; simp [D, R])]
  refine exists_congr fun s => and_congr_right fun hcy => forall_congr' fun i => ?_
  have hne := (hcy.apply_ne (Set.nontrivial_univ_iff.mpr
    (Fin.nontrivial_iff_two_le.mpr (by omega))) (Set.mem_univ i)).symm
  generalize s i = j at *
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [hdist, hrad, hrad]
  simpa only [D, e.symm_apply_apply, Adj] using
    (spec i j (fun he => hne (congrArg e he))).2

end Block

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
