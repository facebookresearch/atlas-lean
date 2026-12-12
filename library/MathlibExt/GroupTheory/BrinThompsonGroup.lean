/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Brin–Thompson groups

The group `nV` consists of the homeomorphisms of a finite power of Cantor space that replace
coordinate prefixes on a finite partition into dyadic boxes. One can also describe the same
condition locally, at every point. For composition, refine both prefix rules to the same
intermediate coordinate depths. For the finite-partition characterization, compactness gives a
finite cover by boxes with prefix rules; a single common depth refines that cover to a partition.

## References

* M. G. Brin, *Higher dimensional Thompson groups*, Geom. Dedicata **108** (2004), 163–192.
  See Sections 2 and 4.1 of <https://arxiv.org/abs/math/0406046v1>.
-/

@[expose] public section

namespace BrinThompson

/-- The product of `n` copies of the space of infinite binary sequences. -/
abbrev Cube (n : ℕ) := Fin n → ℕ → Bool

/-- The coordinatewise lengths of the prefixes that define a box. -/
abbrev Depth (n : ℕ) := Fin n → ℕ

variable {n : ℕ}

/-- Two points agree on their prefixes up to the given coordinatewise depths. -/
def Agrees (a : Depth n) (x y : Cube n) : Prop :=
  ∀ i k, k < a i → x i k = y i k

/-- The dyadic box whose coordinates begin with the indicated prefixes of `x`. -/
def box (a : Depth n) (x : Cube n) : Set (Cube n) := {y | Agrees a x y}

private theorem Agrees.refl (a : Depth n) (x : Cube n) : Agrees a x x :=
  fun _ _ _ ↦ rfl

private theorem Agrees.symm {a : Depth n} {x y : Cube n} (h : Agrees a x y) :
    Agrees a y x := fun i k hk ↦ (h i k hk).symm

private theorem Agrees.trans {a : Depth n} {x y z : Cube n}
    (h₁ : Agrees a x y) (h₂ : Agrees a y z) : Agrees a x z :=
  fun i k hk ↦ (h₁ i k hk).trans (h₂ i k hk)

private theorem Agrees.of_le {a b : Depth n} {x y : Cube n} (h : Agrees b x y)
    (hab : ∀ i, a i ≤ b i) : Agrees a x y := fun i k hk ↦ h i k (hk.trans_le (hab i))

/-- Prefix boxes are clopen in the product topology. -/
theorem isClopen_box (a : Depth n) (x : Cube n) : IsClopen (box a x) := by
  have he : box a x = ⋂ i : Fin n, ⋂ k : Fin (a i), {y | y i (k : ℕ) = x i k} := by
    ext y
    simp only [box, Set.mem_ofPred_eq, Set.mem_iInter, Agrees]
    exact ⟨fun h i k ↦ (h i k k.isLt).symm, fun h i k hk ↦ (h i ⟨k, hk⟩).symm⟩
  rw [he]
  have cont (i : Fin n) (k : ℕ) : Continuous (fun y : Cube n ↦ y i k) :=
    (continuous_apply k).comp (continuous_apply i)
  refine ⟨isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ ?_,
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun k ↦ ?_⟩
  · exact (isClosed_discrete {x i k}).preimage (cont i k)
  · exact (isOpen_discrete {x i k}).preimage (cont i k)

/-- On the box of depth `a` at `x`, the map replaces the coordinate prefixes by those of
`f x` of depth `b`, leaving every coordinate tail unchanged. -/
def PrefixRule (f : Cube n ≃ₜ Cube n) (x : Cube n) (a b : Depth n) : Prop :=
  ∀ y, Agrees a x y → Agrees b (f x) (f y) ∧
    ∀ i k, f y i (b i + k) = y i (a i + k)

private theorem PrefixRule.recenter {f : Cube n ≃ₜ Cube n} {x y : Cube n} {a b : Depth n}
    (h : PrefixRule f x a b) (hxy : Agrees a x y) : PrefixRule f y a b := by
  intro z hyz
  obtain ⟨hz, tail⟩ := h z (hxy.trans hyz)
  exact ⟨(h y hxy).1.symm.trans hz, tail⟩

private theorem PrefixRule.refine {f : Cube n ≃ₜ Cube n} {x : Cube n} {a b : Depth n}
    (h : PrefixRule f x a b) (t : Depth n) : PrefixRule f x (a + t) (b + t) := by
  intro y hy
  have hb : ∀ i, a i ≤ (a + t) i := fun i ↦ Nat.le_add_right _ _
  obtain ⟨agree, tail⟩ := h y (hy.of_le hb)
  refine ⟨?_, ?_⟩
  · intro i k hk
    by_cases hkb : k < b i
    · exact agree i k hkb
    · have e : b i + (k - b i) = k := by omega
      have ht : a i + (k - b i) < (a + t) i := by
        change k < b i + t i at hk
        change a i + (k - b i) < a i + t i
        omega
      calc
        f x i k = f x i (b i + (k - b i)) := congrArg (f x i) e.symm
        _ = x i (a i + (k - b i)) := (h x (Agrees.refl a x)).2 _ _
        _ = y i (a i + (k - b i)) := hy i _ ht
        _ = f y i (b i + (k - b i)) := (tail _ _).symm
        _ = f y i k := congrArg (f y i) e
  · intro i k
    simpa only [Pi.add_apply, Nat.add_assoc] using tail i (t i + k)

private theorem PrefixRule.comp {f g : Cube n ≃ₜ Cube n} {x : Cube n}
    {a b c d : Depth n} (hg : PrefixRule g x a b) (hf : PrefixRule f (g x) c d) :
    ∃ a' b', PrefixRule (f * g) x a' b' := by
  let t : Depth n := fun i ↦ max (b i) (c i) - b i
  let u : Depth n := fun i ↦ max (b i) (c i) - c i
  have e : b + t = c + u := by
    funext i
    change b i + (max (b i) (c i) - b i) = c i + (max (b i) (c i) - c i)
    omega
  refine ⟨a + t, d + u, ?_⟩
  intro y hy
  obtain ⟨hg₁, hg₂⟩ := hg.refine t y hy
  rw [e] at hg₁
  obtain ⟨hf₁, hf₂⟩ := hf.refine u (g y) hg₁
  refine ⟨hf₁, fun i k ↦ ?_⟩
  change f (g y) i ((d + u) i + k) = y i ((a + t) i + k)
  rw [hf₂, ← e, hg₂]

private theorem PrefixRule.inv {f : Cube n ≃ₜ Cube n} {x : Cube n} {a b : Depth n}
    (h : PrefixRule f x a b) : PrefixRule f⁻¹ (f x) b a := by
  intro w hw
  let y : Cube n := fun i k ↦ if k < a i then x i k else w i (b i + (k - a i))
  have hxy : Agrees a x y := by
    intro i k hk
    simp [y, hk]
  have hy : ∀ i k, y i (a i + k) = w i (b i + k) := by
    intro i k
    have e : a i + k - a i = k := by omega
    simp [y, show ¬ a i + k < a i by omega, e]
  obtain ⟨agree, tail⟩ := h y hxy
  have he : f y = w := by
    funext i k
    by_cases hk : k < b i
    · exact (agree i k hk).symm.trans (hw i k hk)
    · have ek : b i + (k - b i) = k := by omega
      calc
        f y i k = f y i (b i + (k - b i)) := congrArg (f y i) ek.symm
        _ = y i (a i + (k - b i)) := tail i _
        _ = w i (b i + (k - b i)) := hy i _
        _ = w i k := congrArg (w i) ek
  have hw' : f⁻¹ w = y := by rw [← he, Homeomorph.inv_apply, f.symm_apply_apply]
  rw [Homeomorph.inv_apply, f.symm_apply_apply, hw']
  exact ⟨hxy, hy⟩

/-- The homeomorphism `f` admits a finite partition of the cube into pairwise disjoint dyadic
boxes, on each of which `f` acts by a prefix rule. -/
def HasPrefixPartition (f : Cube n ≃ₜ Cube n) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (x : ι → Cube n) (a b : ι → Depth n),
    (∀ y, ∃ i, y ∈ box (a i) (x i)) ∧
    (∀ i j, i ≠ j → Disjoint (box (a i) (x i)) (box (a j) (x j))) ∧
    ∀ i, PrefixRule f (x i) (a i) (b i)

/-- A finite partition by prefix rules is equivalent to a prefix rule at every point. -/
private theorem hasPrefixPartition_iff (f : Cube n ≃ₜ Cube n) :
    HasPrefixPartition f ↔ ∀ x, ∃ a b, PrefixRule f x a b := by
  classical
  constructor
  · rintro ⟨ι, _, x, a, b, cover, _, h⟩ y
    obtain ⟨i, hi⟩ := cover y
    exact ⟨a i, b i, (h i).recenter hi⟩
  · intro h
    choose a b rule using h
    have cover : (Set.univ : Set (Cube n)) ⊆ ⋃ x, box (a x) x := by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, Agrees.refl (a x) x⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
      (fun x ↦ (isClopen_box (a x) x).2) cover
    let k : ℕ := s.sup (fun x ↦ Finset.univ.sup (a x))
    let I := Fin n → Fin k → Bool
    let extend (v : I) : Cube n := fun i j ↦ if hj : j < k then v i ⟨j, hj⟩ else false
    have extend_prefix (v : I) (i : Fin n) (j : Fin k) : extend v i j = v i j := by
      exact dite_eq_left j.isLt
    have chooseRule (v : I) : ∃ b', PrefixRule f (extend v) (fun _ ↦ k) b' := by
      obtain ⟨x, hx, hxv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (extend v)))
      have hk (i : Fin n) : a x i ≤ k :=
        (Finset.le_sup (f := a x) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun z ↦ Finset.univ.sup (a z)) hx)
      let t : Depth n := fun i ↦ k - a x i
      have e : a x + t = fun _ ↦ k := by
        funext i
        change a x i + (k - a x i) = k
        exact Nat.add_sub_of_le (hk i)
      have r := ((rule x).recenter hxv).refine t
      exact ⟨b x + t, e ▸ r⟩
    choose b' rule' using chooseRule
    refine ⟨I, inferInstance, extend, fun _ _ ↦ k, b', ?_, ?_, rule'⟩
    · intro y
      let v : I := fun i j ↦ y i j
      refine ⟨v, ?_⟩
      intro i j hj
      exact extend_prefix v i ⟨j, hj⟩
    · intro u v hne
      refine Set.disjoint_left.mpr fun y hu hv ↦ hne ?_
      funext i j
      exact (extend_prefix u i j).symm.trans
        ((hu i j j.isLt).trans ((hv i j j.isLt).symm.trans (extend_prefix v i j)))

/-- The Brin–Thompson group `nV`: homeomorphisms of a product of `n` Cantor sets that act by
coordinatewise prefix replacements on a finite partition into dyadic boxes. In rank one this is
Thompson's group `V`. -/
def group (n : ℕ) : Subgroup (Cube n ≃ₜ Cube n) where
  carrier := {f | HasPrefixPartition f}
  one_mem' := by
    apply (hasPrefixPartition_iff _).mpr
    intro x
    exact ⟨0, 0, fun _ h ↦ ⟨h, fun _ _ ↦ rfl⟩⟩
  mul_mem' {f g} hf hg := by
    apply (hasPrefixPartition_iff _).mpr
    intro x
    obtain ⟨a, b, h₁⟩ := (hasPrefixPartition_iff g).mp hg x
    obtain ⟨c, d, h₂⟩ := (hasPrefixPartition_iff f).mp hf (g x)
    exact h₁.comp h₂
  inv_mem' {f} hf := by
    apply (hasPrefixPartition_iff _).mpr
    intro y
    obtain ⟨a, b, h⟩ := (hasPrefixPartition_iff f).mp hf (f.symm y)
    refine ⟨b, a, ?_⟩
    simpa only [f.apply_symm_apply] using h.inv

/-- Membership in `nV` can be checked by one prefix rule around each point. -/
theorem mem_group_iff {f : Cube n ≃ₜ Cube n} :
    f ∈ group n ↔ ∀ x, ∃ a b, PrefixRule f x a b :=
  hasPrefixPartition_iff f

/-- The rank-one Brin–Thompson group is Thompson's group `V`. -/
abbrev thompsonV := group 1

end BrinThompson
