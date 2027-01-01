/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.Limit
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A proper nonabelian block

Use triples over the field of three elements with the unitriangular group
law. A noncommuting pair spans the first two coordinates. We take a free
product of two copies before scheduling. A central element of the first
copy fails to commute with its counterpart in the second. The image of
this configuration in the scheduled group gives a proper nonabelian block.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

namespace Seed

private abbrev F := ZMod 3

@[ext] private structure Point where
  a : F
  b : F
  c : F

private def mul (x y : Point) : Point :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩

private def inv (x : Point) : Point := ⟨-x.a, -x.b, x.a * x.b - x.c⟩

private instance instGroupPoint : Group Point where
  mul := mul
  inv := inv
  one := ⟨0, 0, 0⟩
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    ext <;> simp only [mul] <;> ring
  one_mul x := by
    change mul ⟨0, 0, 0⟩ x = x
    ext <;> simp [mul]
  mul_one x := by
    change mul x ⟨0, 0, 0⟩ = x
    ext <;> simp [mul]
  inv_mul_cancel x := by
    change mul (inv x) x = ⟨0, 0, 0⟩
    ext <;> simp [mul, inv]

private instance instCountablePoint : Countable Point :=
  Function.Injective.countable (f := fun p : Point ↦ (p.a, p.b, p.c))
    fun _ _ e ↦ by simpa [Point.ext_iff] using e

private lemma comm (x y : Point) : x * y = y * x ↔ x.a * y.b = x.b * y.a := by
  change mul x y = mul y x ↔ _
  simp only [Point.ext_iff, mul]
  rw [add_comm y.a, add_comm y.b, add_comm y.c, mul_comm y.a]
  simp

private lemma central {x : Point} (ha : x.a = 0) (hb : x.b = 0) :
    x ∈ Z (⊤ : Subgroup Point) :=
  mem_Z.mpr ⟨Subgroup.mem_top _, fun y _ ↦ (comm _ _).mpr (by simp [ha, hb])⟩

private lemma multiple {M : Subgroup Point} {x : Point} (hx : x ∈ M) (k : F) :
    ∃ p ∈ M, p.a = k * x.a ∧ p.b = k * x.b := by
  have cases3 : ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  rcases cases3 k with rfl | rfl | rfl
  · exact ⟨1, M.one_mem, (zero_mul _).symm, (zero_mul _).symm⟩
  · exact ⟨x, hx, (one_mul _).symm, (one_mul _).symm⟩
  · exact ⟨x⁻¹, M.inv_mem hx, (neg_one_mul _).symm, (neg_one_mul _).symm⟩

private lemma full : Full (⊤ : Subgroup Point) := by
  intro M hz x _ y _ h hx hy w _
  have hd := sub_ne_zero.mpr (mt (comm x y).mpr h)
  obtain ⟨p, hp, ha, hb⟩ := multiple hx ((w.a * y.b - w.b * y.a) / (x.a * y.b - x.b * y.a))
  obtain ⟨q, hq, hc, hd'⟩ := multiple hy ((x.a * w.b - x.b * w.a) / (x.a * y.b - x.b * y.a))
  have he : p.a + q.a = w.a ∧ p.b + q.b = w.b := by
    rw [ha, hb, hc, hd']
    constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd] <;>
      ring
  apply (M.mul_mem_cancel_left (M.inv_mem (M.mul_mem hp hq))).mp
  apply hz
  change mul (inv (mul p q)) w ∈ _
  apply central <;> simp [mul, inv, he.1, he.2]

private theorem point_block : Block (⊤ : Subgroup Point) :=
  ⟨⟨⟨⟨0, 0, 1⟩, central rfl rfl, fun e ↦ one_ne_zero (α := F) (congrArg Point.c e)⟩,
    full⟩, malnormal_top⟩

private theorem system : System Point := by
  refine ⟨?_, fun x _ ↦ ⟨⊤, point_block, Subgroup.mem_top _⟩⟩
  intro x h
  change mul x x = ⟨0, 0, 0⟩ at h
  have hz : ∀ t : F, t + t = 0 → t = 0 := by decide
  simp only [Point.ext_iff, mul] at h
  have ha := hz _ h.1
  exact Point.ext ha (hz _ h.2.1) (hz _ (by simpa [ha] using h.2.2))

private theorem start :
    ∃ (G : Type) (_ : Group G) (_ : Countable G), System G ∧
      ∃ a b c d : G, a * b ≠ b * a ∧ a * c = c * a ∧ b * c = c * b ∧ c * d ≠ d * c := by
  let l : Unit →* Point := 1
  let f := Amalgam.left l l
  let g := Amalgam.right l l
  have hi : Function.Injective l := fun _ _ _ ↦ Subsingleton.elim _ _
  have hf : Function.Injective f := Amalgam.left_inj hi hi
  have hm : Block ((⊤ : Subgroup Point).map f) := free_block Point point_block
  let x : Point := ⟨1, 0, 0⟩
  let y : Point := ⟨0, 1, 0⟩
  let z : Point := ⟨0, 0, 1⟩
  have hz : z ≠ 1 := fun e ↦ one_ne_zero (α := F) (congrArg Point.c e)
  have hn : g z ∉ f.range := by
    intro e
    have ht := (CosetTree.across_iff (Amalgam.injective hi hi)
      (i := true) (j := false) (by decide) (x := z)).mp (CosetTree.fixes_root.mpr e)
    change z ∈ l.range at ht
    rw [show l = 1 from rfl, MonoidHom.range_one, Subgroup.mem_bot] at ht
    exact hz ht
  refine ⟨Amalgam.Product l l, inferInstance, Amalgam.countable l l, free_system system system,
    f x, f y, f z, g z, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_mul]
    exact fun e ↦ (by simp [comm, x, y] : x * y ≠ y * x) (hf e)
  · rw [← map_mul, ← map_mul, (comm x z).mpr (by simp [z])]
  · rw [← map_mul, ← map_mul, (comm y z).mpr (by simp [z])]
  · intro e
    exact hn (Subgroup.map_le_range _ _ (hm.mal.comm ⟨z, Subgroup.mem_top _, rfl⟩
      (fun eq ↦ hz (hf (eq.trans (map_one f).symm))) e))

end Seed

/-- In a scheduled group, suppose two noncommuting elements commute with a
common element that fails to commute with a fourth element. Then there is a
proper block strictly containing its center. -/
public theorem Scheduled.proper {G : Type} [Group G] (h : Scheduled G)
    {a b c d : G} (hab : a * b ≠ b * a) (ha : a * c = c * a)
    (hb : b * c = c * b) (hd : c * d ≠ d * c) :
    ∃ M : Subgroup G, Block M ∧ M ≠ ⊤ ∧ Z M ≠ M := by
  have hn : c ≠ 1 := by rintro rfl; simp at hd
  obtain ⟨M, hm, hc⟩ := h.cover hn
  have hx := hm.mal.comm hc hn ha.symm
  have hy := hm.mal.comm hc hn hb.symm
  refine ⟨M, hm, ?_, ?_⟩
  · intro e
    have hz := hm.full.two hx hy hab hc ha hb
    exact hd ((mem_Z.mp hz).2 d (by rw [e]; exact Subgroup.mem_top _)).symm
  · intro e
    exact hab ((mem_Z.mp (show b ∈ Z M by rwa [e])).2 a hx)

/-- There exists a scheduled group with two distinct blocks such that
the first is larger than its center. -/
public theorem exists_pair :
    ∃ (G : Type) (_ : Group G), Scheduled G ∧
      ∃ M N : Subgroup G, Block M ∧ Block N ∧ M ≠ N ∧ Z M ≠ M := by
  obtain ⟨H, gH, cH, s, x, y, z, w, hxy, hx, hy, hw⟩ := Seed.start
  obtain ⟨G, g, f, hi, h⟩ := Schedule.embed s
  suffices hp : ∃ M : Subgroup G, Block M ∧ M ≠ ⊤ ∧ Z M ≠ M by
    obtain ⟨M, hm, ht, hc⟩ := hp
    obtain ⟨a, _, ha⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
    obtain ⟨N, hn, hb⟩ := h.cover (show a ≠ 1 by rintro rfl; exact ha M.one_mem)
    exact ⟨G, g, h, M, N, hm, hn, fun e ↦ ha (e.symm ▸ hb), hc⟩
  apply h.proper (a := f x) (b := f y) (c := f z) (d := f w)
  · rw [← map_mul, ← map_mul]
    exact fun e ↦ hxy (hi e)
  · rw [← map_mul, hx, map_mul]
  · rw [← map_mul, hy, map_mul]
  · rw [← map_mul, ← map_mul]
    exact fun e ↦ hw (hi e)

end MathlibExt.GroupTheory.CentralizerBlocks
