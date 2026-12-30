/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

/-!
# Matching occurrences in the moving slots
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem match_fibers {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq V]
    (f : I → V) (g : J → V) (h : ∀ v, (Finset.univ.filter (f · = v)).card =
      (Finset.univ.filter (g · = v)).card) : ∃ p : I ≃ J, ∀ i, g (p i) = f i := by
  classical
  let fiber (v : V) : {i // f i = v} ≃ {j // g j = v} := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_subtype] using h v)
  let p := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fiber).trans
    (Equiv.sigmaFiberEquiv g))
  exact ⟨p, fun i ↦ (fiber (f i) ⟨i, rfl⟩).property⟩

/-- **Matching the changed occurrences.** Suppose two labelings of a finite set $I$ have the
same multiplicity for each label. There is a permutation of precisely the slots at which
they differ taking each blue occurrence to a red occurrence of the same label.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: transformers; occurrence matching for tight cycles)][glockKuhnLoOsthus2023]. -/
public theorem match_changed_occurrences {I V : Type*} [Fintype I] [DecidableEq V]
    (red blue : I → V) (hc : ∀ v, (Finset.univ.filter (red · = v)).card =
      (Finset.univ.filter (blue · = v)).card) :
    ∃ p : Equiv.Perm {i // red i ≠ blue i}, ∀ i, red (p i).val = blue i.val := by
  classical
  have count (f : I → V) (v : V) :
      (Finset.univ.filter (fun i : {j // red j ≠ blue j} ↦ f i = v)).card =
      ((Finset.univ.filter (f · = v)).filter (fun i ↦ red i ≠ blue i)).card := by
    let A := Finset.univ.filter (fun i : {j // red j ≠ blue j} ↦ f i = v)
    let B := (Finset.univ.filter (f · = v)).filter (fun i ↦ red i ≠ blue i)
    have he : A.image Subtype.val = B := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hi).2⟩, i.property⟩
      · intro hx
        obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_image.mpr ⟨⟨x, h₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp h₁).2⟩, rfl⟩
    exact (Finset.card_image_of_injective A Subtype.val_injective).symm.trans
      (congrArg Finset.card he)
  apply match_fibers (fun i : {j // red j ≠ blue j} ↦ blue i.val)
    (fun i : {j // red j ≠ blue j} ↦ red i.val)
  intro v
  rw [count blue, count red]
  have same : ((Finset.univ.filter (blue · = v)).filter fun i ↦ ¬red i ≠ blue i) =
      ((Finset.univ.filter (red · = v)).filter fun i ↦ ¬red i ≠ blue i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    grind
  have h₁ := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (blue · = v))
    (p := fun i ↦ red i ≠ blue i)
  have h₂ := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (red · = v))
    (p := fun i ↦ red i ≠ blue i)
  rw [same] at h₁
  rw [hc] at h₂
  omega

private theorem order_family {V : Type*} [DecidableEq V] (k : ℕ) (A : Finset (Finset V))
    (hA : ∀ e ∈ A, e.card = k) : ∃ r : ↥A → Fin k ↪ V,
      (∀ i, Finset.univ.image (r i) = i.val) ∧ ∀ v,
        (Finset.univ.filter (fun p : ↥A × Fin k ↦ r p.1 p.2 = v)).card =
          (A.filter (v ∈ ·)).card := by
  classical
  let E (i : ↥A) : Fin k ≃ ↥i.val := Fintype.equivOfCardEq (by simp [hA _ i.property])
  let r (i : ↥A) := (E i).toEmbedding.trans (Function.Embedding.subtype (· ∈ i.val))
  have hit (i : ↥A) : Finset.univ.image (r i) = i.val := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ ↦ h ▸ (E i j).property, fun h ↦ ⟨(E i).symm ⟨v, h⟩,
      congrArg Subtype.val ((E i).apply_symm_apply _)⟩⟩
  refine ⟨r, hit, fun v ↦ ?_⟩
  let S := Finset.univ.filter (fun p : ↥A × Fin k ↦ r p.1 p.2 = v)
  let f (p : ↥A × Fin k) := p.1.val
  have inj : Set.InjOn f S := by
    rintro ⟨i, a⟩ hi ⟨j, b⟩ hj he
    have hij : i = j := Subtype.ext he
    subst j
    exact Prod.ext rfl ((r i).injective
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
  have he : S.image f = A.filter (v ∈ ·) := by
    ext e
    constructor
    · intro h
      obtain ⟨⟨i, j⟩, hi, rfl⟩ := Finset.mem_image.mp h
      have hh : r i j = v := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨i.property, hh ▸ (E i j).property⟩
    · intro h
      obtain ⟨he, hv⟩ := Finset.mem_filter.mp h
      let i : ↥A := ⟨e, he⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ((hit i).symm ▸ (show v ∈ i.val from hv))
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  exact (Finset.card_image_of_injOn inj).symm.trans (congrArg Finset.card he)

/-- **Aligning two equal-degree families.** Let $A, B$ be finite families of $k$-sets, with
$k>0$, and suppose their vertex degrees agree at every vertex. Both have injective orderings
of their edges on the same row index set, with distinct edge sets in each list and equal
multiplicity of each letter over all row positions.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: degree balancing; row matching)][glockKuhnLoOsthus2023]. -/
public theorem equal_degree_rows {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (A B : Finset (Finset V)) (ha : ∀ e ∈ A, e.card = k) (hb : ∀ e ∈ B, e.card = k)
    (hdeg : ∀ v, (A.filter (v ∈ ·)).card = (B.filter (v ∈ ·)).card) :
    ∃ (r b : ↥A → Fin k ↪ V) (ρ : ↥A ≃ ↥B), (∀ i, Finset.univ.image (r i) = i.val) ∧
      (∀ i, Finset.univ.image (b i) = (ρ i).val) ∧ ∀ v,
        (Finset.univ.filter (fun p : ↥A × Fin k ↦ r p.1 p.2 = v)).card =
          (Finset.univ.filter (fun p : ↥A × Fin k ↦ b p.1 p.2 = v)).card := by
  classical
  obtain ⟨r, hr, h₁⟩ := order_family k A ha
  obtain ⟨b, hb, h₂⟩ := order_family k B hb
  obtain ⟨p, _⟩ := match_fibers (fun p : ↥A × Fin k ↦ r p.1 p.2) (fun p : ↥B × Fin k ↦ b p.1 p.2)
    (fun v ↦ (h₁ v).trans ((hdeg v).trans (h₂ v).symm))
  have hsize : A.card = B.card :=
    Nat.eq_of_mul_eq_mul_right hk (by simpa using Fintype.card_congr p)
  let ρ := Finset.equivOfCardEq hsize
  let E := Equiv.prodCongr ρ (Equiv.refl (Fin k))
  refine ⟨r, fun i ↦ b (ρ i), ρ, hr, fun i ↦ hb (ρ i), fun v ↦ ?_⟩
  rw [h₁, hdeg, ← h₂]
  let S := Finset.univ.filter fun p : ↥A × Fin k ↦ b (ρ p.1) p.2 = v
  have he : S.image E = Finset.univ.filter fun p : ↥B × Fin k ↦ b p.1 p.2 = v := by
    ext t
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro h
      refine Finset.mem_image.mpr ⟨E.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        E.apply_symm_apply t⟩
      have hh := (Finset.mem_filter.mp h).2
      simpa [E] using hh
  exact (congrArg Finset.card he).symm.trans (Finset.card_image_of_injective S E.injective)

end MathlibExt.Combinatorics.UniversalCycles
