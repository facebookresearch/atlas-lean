/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.Matching
import Mathlib.Tactic.Group

/-!
# Retaining centers when enlarging blocks

Carry a block and its center into the corresponding subgroups of a larger group.
Adjoining an infinite cyclic direction to a block has this property both for
that block and for any distinct block of the original group. Conjugates of the
enlarged block require a separate argument.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

variable {G H K : Type} [Group G] [Group H] [Group K]

/-- A homomorphism takes the first subgroup into the second and takes its
center into the center of the second. -/
@[expose] public def Carries (f : G →* H) (A : Subgroup G) (N : Subgroup H) : Prop :=
  (∀ x ∈ A, f x ∈ N) ∧ ∀ x ∈ Z A, f x ∈ Z N

variable {f : G →* H} {g : H →* K} {A B : Subgroup G} {N : Subgroup H} {L : Subgroup K}

/-- A homomorphism carries a subgroup and its center into the image and its center. -/
public theorem carries_map (f : G →* H) (A : Subgroup G) : Carries f A (A.map f) :=
  ⟨fun x hx ↦ ⟨x, hx, rfl⟩, fun x hx ↦ map_Z f A ⟨x, hx, rfl⟩⟩

/-- The two containment properties compose. -/
public theorem Carries.trans (h : Carries f A N) (k : Carries g N L) :
    Carries (g.comp f) A L :=
  ⟨fun x hx ↦ k.1 _ (h.1 x hx), fun x hx ↦ k.2 _ (h.2 x hx)⟩

/-- Conjugating both subgroups by corresponding elements preserves both
containments. -/
public theorem Carries.conj (h : Carries f A N) (r : G) :
    Carries f (A.map (MulAut.conj r).toMonoidHom)
      (N.map (MulAut.conj (f r)).toMonoidHom) := by
  have he (x : G) :
      (MulAut.conj (f r)).toMonoidHom (f x) = f ((MulAut.conj r).toMonoidHom x) := by
    change f r * f x * (f r)⁻¹ = f (r * x * r⁻¹)
    rw [map_mul, map_mul, map_inv]
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.1 x hx, he x⟩
  · intro y hy
    obtain ⟨⟨x, hx, rfl⟩, hc⟩ := mem_Z.mp hy
    apply map_Z
    refine ⟨_, h.2 x (mem_Z.mpr ⟨hx, ?_⟩), he x⟩
    intro a ha
    have h' := hc _ ⟨a, ha, rfl⟩
    rw [← map_mul, ← map_mul] at h'
    exact (MulAut.conj r).injective h'

/-- If a block meets a conjugate of another block off the identity, it equals
that conjugate. -/
public theorem Block.eq_conj (h : Block A) (k : Block B) {a r : G}
    (ha : a ∈ A) (hne : a ≠ 1) (hr : r⁻¹ * a * r ∈ B) :
    A = B.map (MulAut.conj r).toMonoidHom := by
  apply h.unique (k.conj r) ha _ hne
  exact ⟨_, hr, by change r * (r⁻¹ * a * r) * r⁻¹ = a; group⟩

/-- A free product of groups admitting systems admits a system by `Amalgam.system`. -/
public theorem free_system (s : System G) (t : System H) :
    System (Amalgam.Product (1 : Unit →* G) (1 : Unit →* H)) :=
  Amalgam.system (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (by rw [MonoidHom.range_one]; exact malnormal_bot) s t

/-- A block of the first factor remains a block in a free product by
`CosetTree.left_block`. -/
public theorem free_block (H : Type) [Group H] (h : Block A) :
    Block (A.map (Amalgam.left (1 : Unit →* G) (1 : Unit →* H))) := by
  have hi := Amalgam.injective (l := (1 : Unit →* G)) (r := (1 : Unit →* H))
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
  apply CosetTree.left_block hi h
  intro r a _ hr
  change r⁻¹ * a * r ∈ (1 : Unit →* G).range at hr
  rw [MonoidHom.range_one, Subgroup.mem_bot] at hr
  simpa [mul_assoc] using congrArg (fun z ↦ r * z * r⁻¹) hr

namespace Directions

private lemma odd_cyclic (x : Cyclic) (h : x * x = 1) : x = 1 := by
  have he : x.toAdd + x.toAdd = 0 := congrArg Multiplicative.toAdd h
  exact Multiplicative.toAdd.injective (show x.toAdd = 0 by omega)

/-- The infinite cyclic group admits a system. -/
public theorem cyclic_system : System Cyclic := by
  refine ⟨odd_cyclic, fun x hx ↦ ⟨⊤, ⟨?_, malnormal_top⟩, Subgroup.mem_top _⟩⟩
  exact shape_of_comm (Subgroup.mem_top _) hx (fun a _ b _ ↦ mul_comm a b)

/-- Extending a block by an infinite cyclic direct factor gives a group
with a system when the original group has one. -/
public theorem prod_system (s : System G) (h : Block A) : System (A × Cyclic) := by
  refine ⟨?_, fun _ _ ↦ ⟨⊤, ⟨h.subtype.prod, malnormal_top⟩, Subgroup.mem_top _⟩⟩
  intro p he
  exact Prod.ext (Subtype.ext (s.odd p.1 (congrArg (fun z ↦ z.1.val) he)))
    (odd_cyclic p.2 (congrArg Prod.snd he))

/-- Adjoining an infinite cyclic direction to a block preserves the existence
of a system. -/
public theorem system (s : System G) (h : Block B) : System (Stage B) :=
  CosetTree.system (inj B) (by
    change Malnormal B.subtype.range
    rw [Subgroup.range_subtype]
    exact h.mal) (by
    intro i
    cases i
    · exact s
    · exact prod_system s h)

/-- If `f` and `j` agree on the copy of `A` with zero cyclic coordinate, `f` carries
`A` and its center into the range of `j` and its center. The image under `j` of the
cyclic generator is central in that range. -/
public theorem carries_prod (A : Subgroup G) (f : G →* H) (j : (A × Cyclic) →* H)
    (he : ∀ x : A, f x = j (x, 1)) :
    Carries f A j.range ∧ j (1, Multiplicative.ofAdd 1) ∈ Z j.range := by
  refine ⟨⟨fun x hx ↦ ⟨(⟨x, hx⟩, 1), (he ⟨x, hx⟩).symm⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨hm, hc⟩ := mem_Z.mp hx
    rw [show f x = _ from he ⟨x, hm⟩]
    refine mem_Z.mpr ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg j (Prod.ext (Subtype.ext (hc p.1 p.1.property)) (mul_comm p.2 1))
  · refine mem_Z.mpr ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg j (Prod.ext (by simp) (mul_comm p.2 _))

/-- The right factor of the extension at a block is a block. -/
public theorem right_block (h : Block B) : Block (aux B).range := by
  rw [MonoidHom.range_eq_map]
  have hm : Malnormal B.subtype.range := by rw [Subgroup.range_subtype]; exact h.mal
  exact Block.map ⟨h.subtype.prod, malnormal_top⟩ (aux_inj B) (CosetTree.right_mal (inj B) hm)

/-- Extending at `B` carries a distinct block `A` and its center to a block
near the left vertex. This includes distinct conjugate blocks. -/
public theorem prepare (ha : Block A) (hb : Block B) (hd : A ≠ B) :
    ∃ N : Subgroup (Stage B), Block N ∧ Near B N ∧ Carries (incl B) A N := by
  suffices h : ∃ N : Subgroup (Stage B), Block N ∧ Carries (incl B) A N ∧
      ∃ v, (v = u B ∨ (CosetTree.graph (span B)).Adj (u B) v) ∧ ∀ a ∈ N, a • v = v by
    obtain ⟨N, hn, hc, hv⟩ := h
    refine ⟨N, hn, ⟨hv, ?_⟩, hc⟩
    intro a h hn' he
    have he' := hn.unique (right_block hb) h (CosetTree.fixes_root.mp he) hn'
    obtain ⟨x, hx, hne⟩ := ha.center
    have hm := (mem_Z.mp hx).1
    have hx' : incl B x ∈ (aux B).range := he' ▸ hc.1 x hm
    exact hd (ha.unique hb hm ((across B x).mp (CosetTree.fixes_root.mpr hx')) hne)
  by_cases h : GroupTheory.Kurosh.ConjTrivial A B
  · have hm : GroupTheory.Kurosh.ConjTrivial A B.subtype.range := by
      rw [Subgroup.range_subtype]
      exact h
    refine ⟨_, CosetTree.left_block (inj B) ha hm, carries_map (incl B) A,
      u B, Or.inl rfl, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact fix_u B a
  · unfold GroupTheory.Kurosh.ConjTrivial at h
    push Not at h
    obtain ⟨r, a, h, hr, hn⟩ := h
    rw [ha.eq_conj hb h hn hr]
    refine ⟨_, (right_block hb).conj (incl B r),
      (carries_prod B (incl B) (aux B) (glue B)).1.conj r,
      incl B r • w B, Or.inr ?_, ?_⟩
    · have h := CosetTree.smul_adj (incl B r)
        (show (CosetTree.graph (span B)).Adj (u B) (w B) from CosetTree.adjacent (by decide) 1)
      rwa [fix_u] at h
    · rintro _ ⟨a, ha', rfl⟩
      change (incl B r * a * (incl B r)⁻¹) • (incl B r • w B) = _
      rw [mul_smul, inv_smul_smul, mul_smul, show a • w B = w B from
        CosetTree.fixes_root.mpr ha']

end Directions

end MathlibExt.GroupTheory.CentralizerBlocks
