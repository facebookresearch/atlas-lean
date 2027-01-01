/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25

/-!
# Detecting quasi-identities by homomorphisms

For a finite group, every entry in its multiplication table can be made a premise of a single
quasi-identity. Its conclusion tests a specified element in every homomorphic image.
-/

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis

open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

/-- **Evaluation commutes with homomorphisms.** Evaluating a group word in the images of an
assignment gives the image of the original evaluation. -/
public theorem map_word {I K G : Type} [Group K] [Group G] (f : K →* G) (a : I → K)
    (w : FreeGroup I) : f (FreeGroup.lift a w) = FreeGroup.lift (f ∘ a) w :=
  FreeGroup.lift_unique (f.comp (FreeGroup.lift a)) (by simp)

/-- **Multiplication-table quasi-identity.** Given a finite group $K$ and an element $z$ of $K$,
there is a quasi-identity which holds in a group $H$ precisely if every homomorphism from $K$
to $H$ kills $z$. -/
public theorem exists_table_rule (K : Type) [Group K] [Finite K] (z : K) :
    ∃ q : QuasiIdentity, ∀ (H : Type) [Group H], q.HoldsIn H ↔ ∀ f : K →* H, f z = 1 := by
  classical
  let fK := Fintype.ofFinite K
  let e := Fintype.equivFin K
  let v (k : K) := FreeGroup.of (e k)
  let r (p : K × K) := v p.1 * v p.2 / v (p.1 * p.2)
  let q : QuasiIdentity := ⟨_, ((Finset.univ : Finset (K × K)).image r).toList, v z⟩
  refine ⟨q, fun H instH => ?_⟩
  have prem (x : Fin (Fintype.card K) → H) :
      (∀ w ∈ q.premises, FreeGroup.lift x w = 1) ↔
        ∀ i j : K, x (e (i * j)) = x (e i) * x (e j) := by
    constructor
    · intro h i j
      have hm := h (r (i, j)) (Finset.mem_toList.mpr
        (Finset.mem_image_of_mem r (Finset.mem_univ _)))
      symm
      simpa [r, v, div_eq_one] using hm
    · intro h w hw
      obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hw)
      simp [r, v, h]
  constructor
  · intro h f
    let x := f ∘ e.symm
    have hx := h x ((prem x).2 (by simp [x]))
    simpa [q, v, x] using hx
  · intro h x hx
    let f := MonoidHom.mk' (x ∘ e) ((prem x).1 hx)
    simpa [q, f, v] using h f

/-- **Residual characterization for finite groups.** A finite group $K$ satisfies all the
quasi-identities of $G$ exactly when every nonidentity element of $K$ survives under some
homomorphism from $K$ to $G$. -/
public theorem models_quasiTheory_iff_separated {K G : Type} [Group K] [Group G] [Finite K] :
    Models (quasiTheory G) K ↔ ∀ z : K, z ≠ 1 → ∃ f : K →* G, f z ≠ 1 := by
  classical
  constructor
  · intro h z hz
    by_contra! hn
    obtain ⟨q, hq⟩ := exists_table_rule K z
    exact hz ((hq K).1 (h q ((hq G).2 hn)) (MonoidHom.id K))
  · intro h q hq x hx
    by_contra hn
    obtain ⟨f, hf⟩ := h _ hn
    apply hf
    rw [map_word]
    exact hq _ fun w hw => by rw [← map_word, hx w hw, map_one]

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis
