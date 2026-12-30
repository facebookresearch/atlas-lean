/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Kaehler.RingSquare
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Fin.Parity
public import MathlibExt.AlgebraicGeometry.CrystallinePrismaticComparison.Internal.KoszulComparison

/-!
# Čech complexes of families of complexes

Let `I` be a type. A `Cg I` assigns a complex to every tuple `i : Fin (a + 1) → I`, functorially
in reindexing. Its Čech complex `Cg.seq` has in column `a` the product over all tuples of length
`a + 1`, with the product differential multiplied by `(-1) ^ a`.

A `Cg.Trunc` is a compatible family of truncation operators `P n`. A Čech cocycle killed by full
truncation vanishes in the first column and is a coboundary in later columns (`Cg.Trunc.exact_zero`,
`Cg.Trunc.exact`).
-/

@[expose] noncomputable section

universe u v

open Finset

namespace MathlibExt.CrystallineComparison.Internal

namespace Gdg

/-- Products of complexes. -/
public def pi {ι : Type} (X : ι → Gdg.{u}) : Gdg.{u} where
  M := ∀ i, (X i).M
  d := AddMonoidHom.mk' (fun x i => (X i).d (x i)) fun _ _ => funext fun _ => map_add _ _ _
  H k :=
    { carrier := {x | ∀ i, x i ∈ (X i).H k}
      zero_mem' := fun _ => zero_mem _
      add_mem' := fun hx hy i => add_mem (hx i) (hy i)
      neg_mem' := fun hx i => neg_mem (hx i) }
  d_mem k _ hx i := (X i).d_mem k _ (hx i)
  d_d _ := funext fun i => (X i).d_d _

/-- Products of maps of complexes. -/
public def Hom.pi {ι : Type} {X : ι → Gdg.{u}} {Y : ι → Gdg.{v}} (φ : ∀ i, Hom (X i) (Y i)) :
    Hom (Gdg.pi X) (Gdg.pi Y) where
  f := AddMonoidHom.mk' (fun x i => (φ i).f (x i)) fun _ _ => funext fun _ => map_add _ _ _
  f_mem k _ hx i := (φ i).f_mem k _ (hx i)
  f_d _ := funext fun i => (φ i).f_d _

private theorem Hom.QI.pi {ι : Type} {X : ι → Gdg.{u}} {Y : ι → Gdg.{v}} {φ : ∀ i, Hom (X i) (Y i)}
    (h : ∀ i, (φ i).QI) : (Hom.pi φ).QI := by
  intro k a ha b hb hda hab
  choose x hx y hy h1 h2 using fun i => h i k (a i) (ha i) (b i) (hb i) (congrFun hda i)
    (congrFun hab i)
  exact ⟨x, hx, y, hy, funext h1, funext h2⟩

/-- A group as a complex concentrated in degree zero. -/
public def deg0 (N : Type u) [AddCommGroup N] : Gdg.{u} where
  M := N
  d := 0
  H k :=
    { carrier := {x | k ≠ 0 → x = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun hx hy h => by rw [hx h, hy h, add_zero]
      neg_mem' := fun hx h => by rw [hx h, neg_zero] }
  d_mem _ _ _ := zero_mem _
  d_d _ := rfl

/-- The map of complexes concentrated in degree zero given by a map of groups. -/
public def Hom.deg0 {N : Type u} {N' : Type v} [AddCommGroup N] [AddCommGroup N'] (f : N →+ N') :
    Hom (Gdg.deg0 N) (Gdg.deg0 N') where
  f := f
  f_mem _ _ hx h := (congrArg f (hx h)).trans (map_zero f)
  f_d _ := map_zero f

/-- The identity behind the vanishing of the square of a Čech differential. -/
public theorem sum_succAbove_succAbove {M : Type*} [AddCommGroup M] {a : ℕ}
    (F : (Fin (a + 1) → Fin (a + 3)) → M) : ∑ j : Fin (a + 3), ∑ k : Fin (a + 2),
      (-1 : ℤ) ^ ((j : ℕ) + k) • F (j.succAbove ∘ k.succAbove) = 0 := by
  rw [← sum_product']
  refine sum_involution (fun u _ => (u.1.succAbove u.2, u.2.predAbove u.1)) (fun u _ => ?_)
    (fun u _ _ h => ?_) (fun _ _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩) fun u _ => ?_
  · have h2 : (u.1.succAbove u.2).succAbove ∘ (u.2.predAbove u.1).succAbove =
        u.1.succAbove ∘ u.2.succAbove :=
      funext fun k => Fin.succAbove_succAbove_succAbove_predAbove u.1 u.2 k
    dsimp only
    rw [h2, Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, add_neg_cancel]
  · exact Fin.succAbove_ne u.1 u.2 (congrArg Prod.fst h)
  · refine Prod.ext ?_ ?_
    · exact Fin.succAbove_succAbove_predAbove u.1 u.2
    · exact Fin.predAbove_predAbove_succAbove u.1 u.2

/-- A complex for every nonempty finite tuple of elements of `I`, functorial in reindexing. -/
public structure Cg (I : Type) where
  /-- The complex of a tuple. -/
  G : ∀ {a : ℕ}, (Fin (a + 1) → I) → Gdg.{u}
  /-- The maps of a reindexing. -/
  m : ∀ {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (i : Fin (a + 1) → I), Hom (G (i ∘ θ)) (G i)
  /-- Reindexing by the identity fixes every element. -/
  m_id : ∀ {a : ℕ} (i : Fin (a + 1) → I) (x : (G i).M), (m id i).f x = x
  /-- The maps induced by successive reindexings compose to the map of the composite. -/
  m_comp : ∀ {a b c : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (η : Fin (c + 1) → Fin (b + 1))
    (i : Fin (a + 1) → I) (x : (G (i ∘ θ ∘ η)).M),
    (m θ i).f ((m η (i ∘ θ)).f x) = (m (θ ∘ η) i).f x

namespace Cg

variable {I : Type} (C : Cg.{u} I)

/-- The Čech differential. -/
public def cd (a : ℕ) : (Gdg.pi fun i : Fin (a + 1) → I => C.G i).M →+
    (Gdg.pi fun i : Fin (a + 2) → I => C.G i).M :=
  AddMonoidHom.mk' (fun x i => ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) •
    (C.m j.succAbove i).f (x (i ∘ j.succAbove))) fun x y => by
      funext i
      change ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) •
          (C.m j.succAbove i).f (x (i ∘ j.succAbove) + y (i ∘ j.succAbove)) = _
      simp only [map_add, smul_add, sum_add_distrib]
      rfl

/-- The Čech differential of a family of complexes is the alternating sum over omissions of one
tuple position. -/
public theorem cd_apply (a : ℕ) (x : ∀ i : Fin (a + 1) → I, (C.G i).M) (i : Fin (a + 2) → I) :
    C.cd a x i = ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) •
      (C.m j.succAbove i).f (x (i ∘ j.succAbove)) := rfl

/-- Consecutive Čech differentials of a family of complexes compose to zero. -/
public theorem cd_cd (a : ℕ) (x : ∀ i : Fin (a + 1) → I, (C.G i).M) :
    C.cd (a + 1) (C.cd a x) = 0 := by
  funext i
  let F : (Fin (a + 1) → Fin (a + 3)) → (C.G i).M := fun θ => (C.m θ i).f (x (i ∘ θ))
  have h1 (j : Fin (a + 3)) : (-1 : ℤ) ^ (j : ℕ) • (C.m j.succAbove i).f
      (∑ k : Fin (a + 2), (-1 : ℤ) ^ (k : ℕ) •
        (C.m k.succAbove (i ∘ j.succAbove)).f (x ((i ∘ j.succAbove) ∘ k.succAbove))) =
        ∑ k : Fin (a + 2), (-1 : ℤ) ^ ((j : ℕ) + k) • F (j.succAbove ∘ k.succAbove) := by
    rw [map_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_zsmul, smul_smul, ← pow_add]
    exact congrArg _ (C.m_comp j.succAbove k.succAbove i (x (i ∘ j.succAbove ∘ k.succAbove)))
  exact (sum_congr rfl fun j _ => h1 j).trans (sum_succAbove_succAbove F)

/-- The Čech differential preserves the common internal degree of a homogeneous family. -/
public theorem cd_mem (a : ℕ) (k : ℤ) (x : ∀ i : Fin (a + 1) → I, (C.G i).M)
    (hx : ∀ i, x i ∈ (C.G i).H k) (i : Fin (a + 2) → I) : C.cd a x i ∈ (C.G i).H k := by
  rw [cd_apply]
  exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ((C.m _ i).f_mem k _ (hx _)) _

/-- **The Čech complex** of a family of complexes. -/
public def seq : Seq.{u} := Seq.ofCommuting (fun a => Gdg.pi fun i : Fin (a + 1) → I => C.G i) C.cd
  C.cd_mem C.cd_cd
  fun a x => by
    funext i
    change ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) •
      (C.m j.succAbove i).f ((C.G _).d (x (i ∘ j.succAbove))) =
        (C.G i).d (∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) •
          (C.m j.succAbove i).f (x (i ∘ j.succAbove)))
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_zsmul, (C.m _ i).f_d]

/-- Maps of families of complexes. -/
public structure Map {I : Type} (C : Cg.{u} I) (C' : Cg.{v} I) where
  /-- The maps of complexes. -/
  φ : ∀ {a : ℕ} (i : Fin (a + 1) → I), Hom (C.G i) (C'.G i)
  /-- The component maps commute with reindexing. -/
  φ_m : ∀ {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (i : Fin (a + 1) → I) (x : (C.G (i ∘ θ)).M),
    (φ i).f ((C.m θ i).f x) = (C'.m θ i).f ((φ (i ∘ θ)).f x)

variable {C} {C' : Cg.{v} I}

/-- The induced map of Čech complexes. -/
public def Map.seq (F : Map C C') : Seq.Map C.seq C'.seq where
  φ a := (Hom.pi fun i => F.φ i).twist _
  φ_h a x := by
    funext i
    change (F.φ i).f (∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) •
      (C.m j.succAbove i).f (x (i ∘ j.succAbove))) = ∑ j : Fin (a + 2), (-1 : ℤ) ^ (j : ℕ) •
        (C'.m j.succAbove i).f ((F.φ _).f (x (i ∘ j.succAbove)))
    rw [map_sum]
    exact sum_congr rfl fun j _ => by rw [map_zsmul, F.φ_m]

/-- A map which is a quasi-isomorphism for every tuple induces a quasi-isomorphism on total Čech
complexes. -/
public theorem Map.qi (F : Map C C') (h : ∀ {a : ℕ} (i : Fin (a + 1) → I), (F.φ i).QI) :
    F.seq.tot.QI :=
  Seq.qi_tot F.seq fun _ => (Hom.QI.pi fun i => h i).twist _

/-! ### Truncation operators -/

private theorem val_succAbove {n : ℕ} (k : Fin (n + 1)) (l : Fin n) :
    (k.succAbove l : ℕ) = if (l : ℕ) < k then (l : ℕ) else l + 1 := by
  rw [Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

private theorem val_predAbove {n : ℕ} (j : Fin n) (l : Fin (n + 1)) :
    (j.predAbove l : ℕ) = if (j : ℕ) < l then (l : ℕ) - 1 else l := by
  rw [Fin.predAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- The combinatorial identity behind the homotopy given by truncation operators. -/
private theorem homotopy_sum {M : Type*} [AddCommGroup M] (a : ℕ)
    (g : (Fin (a + 1) → Fin (a + 1)) → ℕ → M) :
    (∑ j : Fin (a + 1), ∑ k : Fin (a + 2), (-1 : ℤ) ^ ((j : ℕ) + k) •
      g (j.predAbove ∘ k.succAbove) (if (k : ℕ) ≤ j then (j : ℕ) else j + 1)) +
    (∑ k : Fin (a + 1), ∑ j : Fin a, (-1 : ℤ) ^ ((k : ℕ) + j) •
      g (k.succAbove ∘ j.predAbove) (j + 1)) = g id 0 - g id (a + 1) := by
  let u : Fin (a + 1) → Fin (a + 2) → M := fun j k => (-1 : ℤ) ^ ((j : ℕ) + k) •
    g (j.predAbove ∘ k.succAbove) (if (k : ℕ) ≤ j then (j : ℕ) else j + 1)
  let v : Fin (a + 1) × Fin a → M := fun t => (-1 : ℤ) ^ ((t.1 : ℕ) + t.2) •
    g (t.1.succAbove ∘ t.2.predAbove) (t.2 + 1)
  let w : Fin (a + 1) × Fin a → M := fun t => u t.1 (t.1.castSucc.succAbove (t.1.succAbove t.2))
  have h1 (j : Fin (a + 1)) : ∑ k, u j k = (g id j - g id (j + 1)) + ∑ l, w (j, l) := by
    rw [Fin.sum_univ_succAbove _ j.castSucc, Fin.sum_univ_succAbove _ j, ← add_assoc]
    congr 1
    have h2 : j.predAbove ∘ j.castSucc.succAbove = id := funext fun l => Fin.ext (by
      rw [Function.comp_apply, val_predAbove, val_succAbove, Fin.val_castSucc, id]
      split_ifs <;> omega)
    have h3 : j.predAbove ∘ j.succ.succAbove = id := funext fun l => Fin.ext (by
      rw [Function.comp_apply, val_predAbove, val_succAbove, Fin.val_succ, id]
      split_ifs <;> omega)
    rw [Fin.succAbove_castSucc_self]
    change (-1 : ℤ) ^ ((j : ℕ) + (j.castSucc : ℕ)) • g (j.predAbove ∘ j.castSucc.succAbove)
        (if (j.castSucc : ℕ) ≤ j then (j : ℕ) else j + 1) +
      (-1 : ℤ) ^ ((j : ℕ) + (j.succ : ℕ)) • g (j.predAbove ∘ j.succ.succAbove)
        (if (j.succ : ℕ) ≤ j then (j : ℕ) else j + 1) = _
    rw [h2, h3, Fin.val_castSucc, Fin.val_succ, ite_eq_left le_rfl,
      ite_eq_right (Nat.not_succ_le_self _), ← add_assoc, pow_succ, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul, one_mul, neg_one_smul, sub_eq_add_neg]
  have h4 : ∑ t, w t = -∑ t, v t := by
    rw [← sum_neg_distrib]
    refine sum_nbij' (fun t => (t.1.succAbove t.2, t.2.predAbove t.1))
      (fun t => (t.1.succAbove t.2, t.2.predAbove t.1)) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (fun t _ => ?_) (fun t _ => ?_) fun t _ => ?_
    · exact Prod.ext (Fin.succAbove_succAbove_predAbove t.1 t.2)
        (Fin.predAbove_predAbove_succAbove t.1 t.2)
    · exact Prod.ext (Fin.succAbove_succAbove_predAbove t.1 t.2)
        (Fin.predAbove_predAbove_succAbove t.1 t.2)
    · obtain ⟨j, l⟩ := t
      have hj := j.isLt
      have hl := l.isLt
      change (-1 : ℤ) ^ ((j : ℕ) + (j.castSucc.succAbove (j.succAbove l) : ℕ)) •
        g (j.predAbove ∘ (j.castSucc.succAbove (j.succAbove l)).succAbove)
          (if (j.castSucc.succAbove (j.succAbove l) : ℕ) ≤ j then (j : ℕ) else j + 1) =
        -((-1 : ℤ) ^ ((j.succAbove l : ℕ) + (l.predAbove j : ℕ)) •
          g ((j.succAbove l).succAbove ∘ (l.predAbove j).predAbove) ((l.predAbove j : ℕ) + 1))
      have hk : (j.castSucc.succAbove (j.succAbove l) : ℕ) =
          if (l : ℕ) < j then (l : ℕ) else l + 2 := by
        rw [val_succAbove, val_succAbove, Fin.val_castSucc]
        split_ifs <;> omega
      have hθ : j.predAbove ∘ (j.castSucc.succAbove (j.succAbove l)).succAbove =
          (j.succAbove l).succAbove ∘ (l.predAbove j).predAbove := funext fun r => Fin.ext (by
        rw [Function.comp_apply, Function.comp_apply, val_predAbove, val_succAbove, hk,
          val_succAbove, val_succAbove, val_predAbove, val_predAbove]
        split_ifs <;> omega)
      rw [hθ, hk, val_succAbove, val_predAbove]
      by_cases h : (l : ℕ) < j
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h.le,
          Nat.sub_add_cancel (by omega), ← neg_smul]
        congr 1
        obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨j - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel]
        ring
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right (by omega), ← neg_smul]
        congr 1
        ring
  have h5 : ∑ j : Fin (a + 1), (g id j - g id (j + 1)) = g id 0 - g id (a + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => g id j - g id (j + 1)) (a + 1)]
    exact sum_range_sub' (g id) (a + 1)
  change (∑ j, ∑ k, u j k) + ∑ k, ∑ j, v (k, j) = _
  rw [sum_congr rfl fun j _ => h1 j, sum_add_distrib, h5, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  change _ + ∑ t, w t + ∑ t, v t = _
  rw [h4, neg_add_cancel_right]

/-- Mutually commuting, degree-preserving additive operators `P n`, with `P 0` the identity,
compatible with reindexings that preserve the specified initial segments. -/
private structure Trunc (C : Cg.{u} I) where
  /-- The operators. -/
  P : ∀ {a : ℕ} (i : Fin (a + 1) → I) (_ : ℕ), (C.G i).M →+ (C.G i).M
  P_zero : ∀ {a : ℕ} (i : Fin (a + 1) → I) (x : (C.G i).M), P i 0 x = x
  P_mem : ∀ {a : ℕ} (i : Fin (a + 1) → I) (n : ℕ) (k : ℤ) (x : (C.G i).M),
    x ∈ (C.G i).H k → P i n x ∈ (C.G i).H k
  P_m : ∀ {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (i : Fin (a + 1) → I) (n n' : ℕ)
    (_ : ∀ k, (θ k : ℕ) < n ↔ (k : ℕ) < n') (x : (C.G (i ∘ θ)).M),
      P i n ((C.m θ i).f x) = (C.m θ i).f (P (i ∘ θ) n' x)
  P_comm : ∀ {a : ℕ} (i : Fin (a + 1) → I) (n n' : ℕ) (x : (C.G i).M),
    P i n (P i n' x) = P i n' (P i n x)

namespace Trunc

variable (T : C.Trunc)

/-- The homotopy. -/
private def ho (a : ℕ) (x : ∀ i : Fin (a + 2) → I, (C.G i).M) (i : Fin (a + 1) → I) : (C.G i).M :=
  ∑ j : Fin (a + 1), (-1 : ℤ) ^ (j : ℕ) •
    (C.m j.predAbove i).f (T.P (i ∘ j.predAbove) (j + 1) (x (i ∘ j.predAbove)))

/-- The terms of the homotopy. -/
private def term {a : ℕ} (x : ∀ i : Fin (a + 1) → I, (C.G i).M) (i : Fin (a + 1) → I)
    (θ : Fin (a + 1) → Fin (a + 1)) (n : ℕ) : (C.G i).M :=
  (C.m θ i).f (T.P (i ∘ θ) n (x (i ∘ θ)))

private theorem ho_cd (a : ℕ) (x : ∀ i : Fin (a + 1) → I, (C.G i).M) (i : Fin (a + 1) → I) :
    T.ho a (C.cd a x) i = ∑ j : Fin (a + 1), ∑ k : Fin (a + 2), (-1 : ℤ) ^ ((j : ℕ) + k) •
      T.term x i (j.predAbove ∘ k.succAbove) (if (k : ℕ) ≤ j then (j : ℕ) else j + 1) := by
  refine sum_congr rfl fun j _ => ?_
  rw [cd_apply, map_sum, map_sum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_zsmul, map_zsmul, smul_smul, ← pow_add]
  congr 1
  rw [T.P_m k.succAbove (i ∘ j.predAbove) (j + 1) (if (k : ℕ) ≤ j then (j : ℕ) else j + 1)
    fun l => by rw [val_succAbove]; split_ifs <;> omega]
  exact C.m_comp _ _ i _

private theorem cd_ho (a : ℕ) (x : ∀ i : Fin (a + 2) → I, (C.G i).M) (i : Fin (a + 2) → I) :
    C.cd a (T.ho a x) i = ∑ k : Fin (a + 2), ∑ j : Fin (a + 1), (-1 : ℤ) ^ ((k : ℕ) + j) •
      T.term x i (k.succAbove ∘ j.predAbove) (j + 1) := by
  rw [cd_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [ho, map_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_zsmul, smul_smul, ← pow_add]
  congr 1
  exact C.m_comp _ _ i _

private theorem term_id_zero {a : ℕ} (x : ∀ i : Fin (a + 1) → I, (C.G i).M) (i : Fin (a + 1) → I) :
    T.term x i id 0 = x i := (C.m_id i _).trans (T.P_zero i _)

private theorem term_id_top {a : ℕ} (x : ∀ i : Fin (a + 1) → I, (C.G i).M) (i : Fin (a + 1) → I)
    (h : T.P i (a + 1) (x i) = 0) : T.term x i id (a + 1) = 0 := (C.m_id i _).trans h

/-- A cocycle in the first column which is killed by full truncation vanishes. -/
private theorem exact_zero (x : ∀ i : Fin 1 → I, (C.G i).M) (hx : C.cd 0 x = 0)
    (h : ∀ i, T.P i 1 (x i) = 0) : x = 0 := by
  funext i
  have h1 := homotopy_sum 0 (T.term x i)
  have h2 : T.ho 0 (C.cd 0 x) i = 0 := by
    rw [hx]
    refine sum_eq_zero fun j _ => ?_
    have h3 : (0 : (Gdg.pi fun i : Fin 2 → I => C.G i).M) (i ∘ j.predAbove) = 0 := rfl
    rw [h3, map_zero, map_zero, smul_zero]
  rw [ho_cd] at h2
  rw [h2, zero_add, term_id_zero, term_id_top T x i (h i), sub_zero] at h1
  rw [← h1]
  exact sum_eq_zero fun k _ => sum_of_isEmpty _

/-- A cocycle in a later column which is killed by full truncation is a coboundary. -/
private theorem exact (a : ℕ) (x : ∀ i : Fin (a + 2) → I, (C.G i).M) (hx : C.cd (a + 1) x = 0)
    (h : ∀ i, T.P i (a + 2) (x i) = 0) : C.cd a (T.ho a x) = x := by
  funext i
  have h1 := homotopy_sum (a + 1) (T.term x i)
  have h2 : T.ho (a + 1) (C.cd (a + 1) x) i = 0 := by
    rw [hx]
    refine sum_eq_zero fun j _ => ?_
    have h3 : (0 : (Gdg.pi fun i : Fin (a + 3) → I => C.G i).M) (i ∘ j.predAbove) = 0 := rfl
    rw [h3, map_zero, map_zero, smul_zero]
  rw [ho_cd] at h2
  rw [h2, zero_add, term_id_zero, term_id_top T x i (h i), sub_zero] at h1
  rw [cd_ho, h1]

private theorem ho_mem (a : ℕ) (k : ℤ) (x : ∀ i : Fin (a + 2) → I, (C.G i).M)
    (hx : ∀ i, x i ∈ (C.G i).H k) (i : Fin (a + 1) → I) : T.ho a x i ∈ (C.G i).H k :=
  AddSubgroup.sum_mem _ fun _ _ =>
    AddSubgroup.zsmul_mem _ ((C.m _ i).f_mem k _ (T.P_mem _ _ k _ (hx _))) _

private theorem P_ho (a : ℕ) (x : ∀ i : Fin (a + 2) → I, (C.G i).M)
    (h : ∀ i, T.P i (a + 2) (x i) = 0) (i : Fin (a + 1) → I) :
    T.P i (a + 1) (T.ho a x i) = 0 := by
  rw [ho, map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [map_zsmul, T.P_m j.predAbove i (a + 1) (a + 2) fun l =>
    ⟨fun _ => l.isLt, fun _ => (j.predAbove l).isLt⟩, T.P_comm, h, map_zero, map_zero, smul_zero]

end Trunc

end Cg

end Gdg

end MathlibExt.CrystallineComparison.Internal

end

/-!
## The comparison for compatible families of framed rings

Let `p` be prime, `S` finite with decidable equality, and let `R i` be reduced `F_p`-algebras
indexed by tuples `i : Fin (a + 1) → I`, functorial in reindexing, with compatible framed families
`z i : S × Fin (a + 1) → R i`. The Čech complex of the universal framed-point rings modulo `p` and
the total Čech complex of the de Rham complexes of `R i` have additively isomorphic cohomology in
each degree (`FrameSystem.equiv`).
-/

@[expose] public noncomputable section

open Finset TensorProduct

namespace MathlibExt.CrystallineComparison.Internal

open FrobRing Koszul

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Functoriality of de Rham complexes -/

section DeRham

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Algebra (ZMod p) R]
  [Algebra (ZMod p) R'] [Algebra (ZMod p) R'']

/-- The map of exterior algebras of differentials induced by a ring map. -/
def drRingHom (f : R →+* R') :
    ExteriorAlgebra R Ω[R⁄ZMod p] →+* ExteriorAlgebra R' Ω[R'⁄ZMod p] :=
  ExteriorAlgebra.mapₛₗ f (KaehlerDifferential.mapOfRingSquare (ZMod p) (ZMod p) R R'
    (RingHom.id _) f (Subsingleton.elim _ _))

private theorem drRingHom_algebraMap (f : R →+* R') (r : R) :
    drRingHom (p := p) f (algebraMap R _ r) = algebraMap R' _ (f r) :=
  ExteriorAlgebra.mapₛₗ_algebraMap _ _ _

/-- The exterior algebra map induced by a ring map between `F_p`-algebras takes the exact one-form
of `r` to that of its image. -/
theorem drRingHom_ι_D (f : R →+* R') (r : R) :
    drRingHom (p := p) f (ExteriorAlgebra.ι R (KaehlerDifferential.D (ZMod p) R r)) =
      ExteriorAlgebra.ι R' (KaehlerDifferential.D (ZMod p) R' (f r)) := by
  rw [drRingHom, ExteriorAlgebra.mapₛₗ_ι, KaehlerDifferential.mapOfRingSquare_D]

/-- Ring maps from the exterior algebra of Kähler differentials over `F_p` are determined by
functions and exact one-forms. -/
private theorem drRingHom_ext {B : Type} [Ring B] {f g : ExteriorAlgebra R Ω[R⁄ZMod p] →+* B}
    (h1 : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h2 : ∀ r, f (ExteriorAlgebra.ι R (KaehlerDifferential.D (ZMod p) R r)) =
      g (ExteriorAlgebra.ι R (KaehlerDifferential.D (ZMod p) R r))) : f = g := by
  refine ExteriorAlgebra.ringHom_ext h1 fun ω => ?_
  induction ω using KaehlerDifferential.DeRham.induction_D (ZMod p) R with
  | D b => exact h2 b
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x hx => rw [map_smul, Algebra.smul_def, map_mul, map_mul, hx, h1]

/-- The map of de Rham complexes induced by a ring map. -/
def drMap (f : R →+* R') : Gdg.Hom (drC (ZMod p) R) (drC (ZMod p) R') where
  f := (drRingHom f).toAddMonoidHom
  f_mem k x hx := by
    suffices main : ∀ x : ExteriorAlgebra R Ω[R⁄ZMod p], x ∈ drDeg (ZMod p) R k →
        drRingHom f x ∈ drDeg (ZMod p) R' k from main x hx
    clear hx x
    intro x hx
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [mem_drDeg_natCast] at hx ⊢
      exact ExteriorAlgebra.mapₛₗ_mem_exteriorPower _ _ n hx
    · rw [mem_drDeg_neg (not_le.mp hk)] at hx ⊢
      rw [hx, map_zero]
  f_d := KaehlerDifferential.mapₛₗ_deRham f _ (KaehlerDifferential.mapOfRingSquare_D
    (ZMod p) (ZMod p) R R' (RingHom.id _) f (Subsingleton.elim _ _))

/-- The identity of an `F_p`-algebra induces the identity on its de Rham complex. -/
theorem drMap_id (x : ExteriorAlgebra R Ω[R⁄ZMod p]) :
    (drMap (p := p) (RingHom.id R)).f x = x := by
  have h : drRingHom (p := p) (RingHom.id R) = RingHom.id _ :=
    drRingHom_ext (fun r => drRingHom_algebraMap _ _) fun r => drRingHom_ι_D _ _
  exact RingHom.congr_fun h x

/-- The map on de Rham complexes of `F_p`-algebras respects composition of ring maps. -/
theorem drMap_comp (f : R →+* R') (g : R' →+* R'') (x : ExteriorAlgebra R Ω[R⁄ZMod p]) :
    (drMap (p := p) g).f ((drMap f).f x) = (drMap (g.comp f)).f x := by
  have h : (drRingHom (p := p) g).comp (drRingHom f) = drRingHom (g.comp f) :=
    drRingHom_ext
      (fun r => by
        rw [RingHom.comp_apply, drRingHom_algebraMap, drRingHom_algebraMap, drRingHom_algebraMap]
        rfl)
      fun r => by
        rw [RingHom.comp_apply, drRingHom_ι_D, drRingHom_ι_D, drRingHom_ι_D]
        rfl
  exact RingHom.congr_fun h x

end DeRham

namespace Koszul

/-! ### Operations on the exterior algebra of a function space -/

section Operations

variable (F : Type) [Field F] {S S' S'' : Type} [Fintype S] [DecidableEq S] [Fintype S']
  [DecidableEq S'] [DecidableEq S'']

omit [Fintype S] in
variable {F} in
/-- For finite `S`, algebra maps from `Lam F S` are determined by the coordinate vectors. -/
theorem lam_hom_ext [Finite S] {B : Type} [Semiring B] [Algebra F B] {f g : Lam F S →ₐ[F] B}
    (h : ∀ s, f (e F s) = g (e F s)) : f = g := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun F S).ext fun s => ?_)
  rw [Pi.basisFun_apply]
  exact h s

/-- The identity on a finite index set induces the identity on the exterior algebra of its function
space. -/
theorem lamMap_id (x : Lam F S) : lamMap F (id : S → S) x = x := by
  have h : lamMap F (id : S → S) = AlgHom.id F _ := lam_hom_ext fun s => lamMap_e F _ s
  exact AlgHom.congr_fun h x

omit [DecidableEq S] in
/-- For composable index maps with finite source and intermediate sets, their induced exterior
algebra maps compose to the map induced by the composite. -/
theorem lamMap_lamMap (θ : S → S') (η : S' → S'') (x : Lam F S) :
    lamMap F η (lamMap F θ x) = lamMap F (η ∘ θ) x := by
  classical
  have h : (lamMap F η).comp (lamMap F θ) = lamMap F (η ∘ θ) := lam_hom_ext fun s => by
    rw [AlgHom.comp_apply, lamMap_e, lamMap_e, lamMap_e]
    rfl
  exact AlgHom.congr_fun h x

/-- The exterior algebra map induced by setting the coordinates in a specified subset to zero. -/
private def kill (S : Type) (P : S → Prop) [DecidablePred P] : Lam F S →ₐ[F] Lam F S :=
  ExteriorAlgebra.map
    { toFun := fun v s => if P s then 0 else v s
      map_add' := fun v w => funext fun s => by by_cases h : P s <;> simp [h]
      map_smul' := fun r v => funext fun s => by by_cases h : P s <;> simp [h] }

omit [Fintype S] in
private theorem kill_e (P : S → Prop) [DecidablePred P] (s : S) :
    kill F S P (e F s) = if P s then 0 else e F s := by
  rw [kill, e, ExteriorAlgebra.map_apply_ι]
  split_ifs with h
  · rw [← map_zero (ExteriorAlgebra.ι F)]
    congr 1
    funext t
    change (if P t then 0 else (Pi.single s 1 : S → F) t) = 0
    split_ifs with h'
    · rfl
    · exact Pi.single_eq_of_ne (fun h'' : t = s => h' (h''.symm ▸ h)) _
  · congr 1
    funext t
    change (if P t then 0 else (Pi.single s 1 : S → F) t) = _
    split_ifs with h'
    · exact (Pi.single_eq_of_ne (M := fun _ => F) (fun h'' : t = s => h (h'' ▸ h')) 1).symm
    · rfl

omit [Fintype S] [DecidableEq S] in
private theorem eps_ι (v : S → F) : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι F v) = 0 := by
  rw [ExteriorAlgebra.algebraMapInv]
  exact ExteriorAlgebra.lift_ι_apply _ _ _ _

omit [Fintype S] [DecidableEq S] in
private theorem eps_deg {k : ℤ} (hk : k ≠ 0) {y : Lam F S} (hy : y ∈ deg F S k) :
    ExteriorAlgebra.algebraMapInv y = 0 := by
  by_cases h : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [deg_natCast] at hy
    cases n with
    | zero => exact absurd rfl hk
    | succ n =>
      change y ∈ LinearMap.range (ExteriorAlgebra.ι F) ^ (n + 1) at hy
      rw [pow_succ'] at hy
      induction hy using Submodule.mul_induction_on' with
      | mem_mul_mem v hv y hy =>
        obtain ⟨v, rfl⟩ := hv
        rw [map_mul, eps_ι, zero_mul]
      | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]
  · rw [deg_neg _ (not_le.mp h), Submodule.mem_bot] at hy
    rw [hy, map_zero]

omit [Fintype S] [DecidableEq S] in
private theorem one_mem_deg : (1 : Lam F S) ∈ deg F S 0 := by
  have h := deg_natCast F (S := S) 0
  rw [Nat.cast_zero] at h
  rw [h]
  exact ExteriorAlgebra.one_mem_exteriorPower

omit [Fintype S] [DecidableEq S] in
/-- For finite `S`, setting every coordinate to zero on generators gives the augmentation followed
by the scalar inclusion. -/
private theorem kill_all [Finite S] {P : S → Prop} [DecidablePred P] (hP : ∀ s, P s) (y : Lam F S) :
    kill F S P y = algebraMap F _ (ExteriorAlgebra.algebraMapInv y) := by
  classical
  have h : kill F S P = (Algebra.ofId F _).comp
      (ExteriorAlgebra.algebraMapInv : Lam F S →ₐ[F] F) := lam_hom_ext fun s => by
    rw [kill_e, ite_eq_left (hP s), AlgHom.comp_apply, e, eps_ι, map_zero]
  exact AlgHom.congr_fun h y

variable {F} {N : Type} [AddCommGroup N] [Module F N]

/-- The projection of the Koszul complex onto its part of degree zero. -/
def aug (F : Type) [Field F] (N S : Type) [AddCommGroup N] [Module F N] :
    N ⊗[F] Lam F S →ₗ[F] N :=
  TensorProduct.lift (LinearMap.mk₂ F (fun n y => ExteriorAlgebra.algebraMapInv y • n)
    (fun n n' y => smul_add _ _ _) (fun r n y => smul_comm _ _ _)
    (fun n y y' => by rw [map_add, add_smul]) (fun r n y => by rw [map_smul, smul_assoc]))

omit [Fintype S] [DecidableEq S] in
private theorem aug_tmul (n : N) (y : Lam F S) : aug F N S (n ⊗ₜ y) =
    ExteriorAlgebra.algebraMapInv y • n := rfl

omit [Fintype S] [DecidableEq S] in
private theorem aug_tmul_one (n : N) : aug F N S (n ⊗ₜ 1) = n := by rw [aug_tmul, map_one, one_smul]

omit [Fintype S] [DecidableEq S] in
private theorem tmul_one_eq_zero {n : N} (h : n = 0) : (n ⊗ₜ 1 : N ⊗[F] Lam F S) = 0 := by
  rw [h, zero_tmul]

omit [Fintype S] [DecidableEq S] in
private theorem tmul_one_mem {n : N} {k : ℤ} (h : k ≠ 0 → n = 0) : n ⊗ₜ 1 ∈ H F N S k := by
  by_cases hk : k = 0
  · subst hk
    exact tmul_mem_H _ (one_mem_deg F)
  · rw [tmul_one_eq_zero (h hk)]
    exact zero_mem _

omit [Fintype S] [DecidableEq S] in
/-- The augmentation kills every homogeneous element of nonzero degree in the Koszul complex. -/
theorem aug_mem {k : ℤ} (hk : k ≠ 0) {x : N ⊗[F] Lam F S} (hx : x ∈ H F N S k) :
    aug F N S x = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, y, hy, rfl⟩ := hx
    rw [aug_tmul, eps_deg F hk hy, zero_smul]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

omit [Fintype S] [DecidableEq S] in
private theorem H_neg {k : ℤ} (hk : k < 0) {x : N ⊗[F] Lam F S} (hx : x ∈ H F N S k) : x = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, y, hy, rfl⟩ := hx
    rw [deg_neg F hk, Submodule.mem_bot] at hy
    rw [hy, tmul_zero]
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | neg x _ hx => rw [hx, neg_zero]

/-- For a finite family of endomorphisms of a vector space, the augmentation kills the image of the
Koszul differential. -/
theorem aug_dd (δ : S → N →ₗ[F] N) (x : N ⊗[F] Lam F S) : aug F N S (dd δ x) = 0 := by
  refine LinearMap.congr_fun (TensorProduct.ext'
    (g := aug F N S ∘ₗ dd δ) (h := 0) (fun n y => ?_)) x
  rw [LinearMap.comp_apply, dd_tmul, map_sum]
  refine sum_eq_zero fun s _ => ?_
  rw [aug_tmul, map_mul, e, eps_ι, zero_mul, zero_smul]

/-- Setting the specified coordinates to zero in the exterior algebra factor of the Koszul complex.
-/
private def killK (N : Type) [AddCommGroup N] [Module F N] (P : S → Prop) [DecidablePred P] :
    N ⊗[F] Lam F S →ₗ[F] N ⊗[F] Lam F S :=
  TensorProduct.map LinearMap.id (kill F S P).toLinearMap

omit [Fintype S] [DecidableEq S] in
private theorem killK_all [Finite S] {P : S → Prop} [DecidablePred P] (hP : ∀ s, P s)
    (x : N ⊗[F] Lam F S) :
    killK N P x = aug F N S x ⊗ₜ 1 := by
  refine LinearMap.congr_fun (TensorProduct.ext'
    (g := killK N P) (h := (TensorProduct.mk F N (Lam F S)).flip 1 ∘ₗ aug F N S)
    (fun n y => ?_)) x
  change n ⊗ₜ kill F S P y = (ExteriorAlgebra.algebraMapInv y • n) ⊗ₜ 1
  rw [kill_all F hP, Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']

omit [Fintype S] [DecidableEq S] in
private theorem killK_none [Finite S] {P : S → Prop} [DecidablePred P] (hP : ∀ s, ¬ P s)
    (x : N ⊗[F] Lam F S) : killK N P x = x := by
  classical
  refine LinearMap.congr_fun (TensorProduct.ext'
    (g := killK N P) (h := LinearMap.id) (fun n y => ?_)) x
  have h : kill F S P = AlgHom.id F _ := lam_hom_ext fun s => by
    rw [kill_e, ite_eq_right (hP s)]
    rfl
  change n ⊗ₜ kill F S P y = n ⊗ₜ y
  rw [h]
  rfl

omit [Fintype S] [DecidableEq S] in
private theorem killK_comm [Finite S] (P Q : S → Prop) [DecidablePred P] [DecidablePred Q]
    (x : N ⊗[F] Lam F S) : killK N P (killK N Q x) = killK N Q (killK N P x) := by
  classical
  refine LinearMap.congr_fun (TensorProduct.ext'
    (g := killK N P ∘ₗ killK N Q) (h := killK N Q ∘ₗ killK N P) (fun n y => ?_)) x
  have h : (kill F S P).comp (kill F S Q) = (kill F S Q).comp (kill F S P) :=
    lam_hom_ext fun s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, kill_e, kill_e]
      by_cases h1 : P s <;> by_cases h2 : Q s <;> simp [h1, h2, kill_e]
  change n ⊗ₜ kill F S P (kill F S Q y) = n ⊗ₜ kill F S Q (kill F S P y)
  exact congrArg _ (AlgHom.congr_fun h y)

omit [Fintype S'] [DecidableEq S] in
private theorem killK_map {N' : Type} [AddCommGroup N'] [Module F N'] (f : N →ₗ[F] N') (θ : S → S')
    (P : S' → Prop) (Q : S → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ s, P (θ s) ↔ Q s)
    (x : N ⊗[F] Lam F S) : killK N' P (TensorProduct.map f (lamMap F θ).toLinearMap x) =
      TensorProduct.map f (lamMap F θ).toLinearMap (killK N Q x) := by
  classical
  refine LinearMap.congr_fun (TensorProduct.ext'
    (g := killK N' P ∘ₗ TensorProduct.map f (lamMap F θ).toLinearMap)
    (h := TensorProduct.map f (lamMap F θ).toLinearMap ∘ₗ killK N Q) (fun n y => ?_)) x
  have h : (kill F S' P).comp (lamMap F θ) = (lamMap F θ).comp (kill F S Q) :=
    lam_hom_ext fun s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, lamMap_e, kill_e, kill_e]
      by_cases h1 : Q s
      · rw [ite_eq_left h1, ite_eq_left ((h s).mpr h1), map_zero]
      · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 ((h s).mp h2), lamMap_e]
  change f n ⊗ₜ kill F S' P (lamMap F θ y) = f n ⊗ₜ lamMap F θ (kill F S Q y)
  exact congrArg _ (AlgHom.congr_fun h y)

omit [Fintype S] [DecidableEq S] in
private theorem killK_mem (P : S → Prop) [DecidablePred P] {k : ℤ} {x : N ⊗[F] Lam F S}
    (hx : x ∈ H F N S k) : killK N P x ∈ H F N S k :=
  map_mem_H _ _ (fun _ hy => map_mem F _ hy) hx

omit [Fintype S'] [DecidableEq S] in
/-- For a linear map and a reindexing with finite source, augmentation after the induced tensor map
equals the linear map after augmentation. -/
theorem aug_map {N' : Type} [AddCommGroup N'] [Module F N'] (f : N →ₗ[F] N') (θ : S → S')
    (x : N ⊗[F] Lam F S) :
    aug F N' S' (TensorProduct.map f (lamMap F θ).toLinearMap x) = f (aug F N S x) := by
  classical
  refine LinearMap.congr_fun (TensorProduct.ext'
    (g := aug F N' S' ∘ₗ TensorProduct.map f (lamMap F θ).toLinearMap)
    (h := f ∘ₗ aug F N S) (fun n y => ?_)) x
  have h : (ExteriorAlgebra.algebraMapInv : Lam F S' →ₐ[F] F).comp (lamMap F θ) =
    (ExteriorAlgebra.algebraMapInv : Lam F S →ₐ[F] F) := lam_hom_ext fun s => by
    rw [AlgHom.comp_apply, lamMap_e, e, eps_ι, e, eps_ι]
  change ExteriorAlgebra.algebraMapInv (lamMap F θ y) • f n =
    f (ExteriorAlgebra.algebraMapInv y • n)
  rw [map_smul]
  exact congrArg (· • f n) (AlgHom.congr_fun h y)

end Operations

end Koszul

/-! ### Families of framed rings -/

/-- A family of reduced `F_p`-algebras indexed by tuples and functorial in reindexing, with
compatible framed families indexed by a finite set `S` with decidable equality times the tuple
positions. -/
structure FrameSystem (p : ℕ) [Fact p.Prime] (I S : Type) [Fintype S] [DecidableEq S] where
  /-- The rings. -/
  R : ∀ {a : ℕ}, (Fin (a + 1) → I) → Type
  /-- The ring of each tuple is commutative. -/
  [ring : ∀ {a : ℕ} (i : Fin (a + 1) → I), CommRing (R i)]
  /-- The ring of each tuple is an algebra over the prime field. -/
  [alg : ∀ {a : ℕ} (i : Fin (a + 1) → I), Algebra (ZMod p) (R i)]
  /-- The restriction maps. -/
  r : ∀ {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (i : Fin (a + 1) → I), R (i ∘ θ) →+* R i
  /-- The restriction along the identity fixes each element. -/
  r_id : ∀ {a : ℕ} (i : Fin (a + 1) → I) (x : R i), r id i x = x
  /-- Successive restrictions agree with restriction along the composite reindexing. -/
  r_comp : ∀ {a b c : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (η : Fin (c + 1) → Fin (b + 1))
    (i : Fin (a + 1) → I) (x : R (i ∘ θ ∘ η)), r θ i (r η (i ∘ θ) x) = r (θ ∘ η) i x
  /-- The families of elements. -/
  z : ∀ {a : ℕ} (i : Fin (a + 1) → I), S × Fin (a + 1) → R i
  /-- Restriction sends a coordinate to the one at the reindexed position with the same coordinate
  label. -/
  r_z : ∀ {a b : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (i : Fin (a + 1) → I) (s : S × Fin (b + 1)),
    r θ i (z (i ∘ θ) s) = z i (Prod.map id θ s)
  /-- In each ring, an element whose `p`-th power is zero vanishes. -/
  reduced : ∀ {a : ℕ} (i : Fin (a + 1) → I) (x : R i), x ^ p = 0 → x = 0
  /-- The chosen family in each ring is framed. -/
  framed : ∀ {a : ℕ} (i : Fin (a + 1) → I), Framed (reduced i) (z i)

namespace FrameSystem

attribute [instance] FrameSystem.ring FrameSystem.alg

variable {I S : Type} [Fintype S] [DecidableEq S] (E : FrameSystem p I S)

section Points

variable {a b c : ℕ} (θ : Fin (b + 1) → Fin (a + 1)) (η : Fin (c + 1) → Fin (b + 1))
  (i : Fin (a + 1) → I)

/-- The ring of the universal framed point. -/
def A : FrobRing p := (E.framed i).choose

/-- The universal framed point. -/
def q : Pt (E.z i) (E.A i) := (E.framed i).choose_spec.choose

/-- The point chosen by the frame system at each tuple is universal. -/
theorem hq : (E.q i).IsUniversal := (E.framed i).choose_spec.choose_spec.choose

/-- The chosen universal point of each tuple in a frame system has zero defect everywhere. -/
theorem defect (x : E.A i) : (E.hq i).Defect (E.reduced i) x = 0 :=
  (E.framed i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose x

private theorem phi_qi : ((E.hq i).phiHom (E.reduced i) (E.defect i)).QI :=
  (E.framed i).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- The transition maps. -/
def tr : Hom (E.A (i ∘ θ)) (E.A i) :=
  (E.hq (i ∘ θ)).lift ((E.q i).restrict (E.r θ i) (Prod.map id θ) (E.r_z θ i))

/-- A transition map of a frame system sends each root to the root at the corresponding reindexed
position. -/
theorem tr_b (s : S × Fin (b + 1)) :
    E.tr θ i ((E.q (i ∘ θ)).b s) = (E.q i).b (Prod.map id θ s) :=
  (E.hq (i ∘ θ)).lift_b _ s

/-- In a frame system, a reduced transition map carries the point's ring map to the ring map of the
new point after restriction. -/
theorem tr_g (x : E.R (i ∘ θ)) :
    (E.tr θ i).bar ((E.q (i ∘ θ)).g x) = (E.q i).g (E.r θ i x) :=
  (E.hq (i ∘ θ)).lift_g _ x

private theorem tr_id : E.tr id i = Hom.id (E.A i) := by
  refine (E.hq i).hom_ext (fun x => ?_) fun s => ?_
  · refine (E.tr_g id i x).trans ?_
    rw [E.r_id, Hom.bar_id]
  · exact E.tr_b id i s

/-- Transition maps of a frame system respect composition of reindexings. -/
theorem tr_comp : (E.tr θ i).comp (E.tr η (i ∘ θ)) = E.tr (θ ∘ η) i := by
  refine (E.hq (i ∘ θ ∘ η)).hom_ext (fun x => ?_) fun s => ?_
  · rw [Hom.bar_comp]
    refine (congrArg _ (E.tr_g η (i ∘ θ) x)).trans ((E.tr_g θ i _).trans ?_)
    rw [E.r_comp]
    exact (E.tr_g (θ ∘ η) i x).symm
  · rw [Hom.comp_apply]
    refine (congrArg _ (E.tr_b η (i ∘ θ) s)).trans ((E.tr_b θ i _).trans ?_)
    exact (E.tr_b (θ ∘ η) i s).symm

/-- The transition maps modulo `p`. -/
def trBar : Bar p (E.A (i ∘ θ)) →ₗ[ZMod p] Bar p (E.A i) :=
  AddMonoidHom.toZModLinearMap p (E.tr θ i).bar.toAddMonoidHom

/-- The reduced transition map of a frame system for the identity reindexing acts as the
identity. -/
theorem trBar_id (x : Bar p (E.A i)) : E.trBar id i x = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (E.A i).red (DFunLike.congr_fun (E.tr_id i) x)

/-- Reduced transition maps of a frame system respect composition of reindexings. -/
theorem trBar_comp (x : Bar p (E.A (i ∘ θ ∘ η))) :
    E.trBar θ i (E.trBar η (i ∘ θ) x) = E.trBar (θ ∘ η) i x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (E.A i).red (DFunLike.congr_fun (E.tr_comp θ η i) x)

/-- In a frame system, the reduced derivative of a transported element is the sum of the transported
reduced derivatives over the corresponding fibre of the index map. -/
theorem Dbar_trBar (x : Bar p (E.A (i ∘ θ))) (s' : S × Fin (a + 1)) :
    (E.hq i).Dbar s' (E.trBar θ i x) =
      ∑ s with Prod.map id θ s = s', E.trBar θ i ((E.hq (i ∘ θ)).Dbar s x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := (E.hq (i ∘ θ)).D_map (E.hq i) (E.tr θ i) (E.r θ i) (Prod.map id θ) (E.tr_g θ i)
    (E.tr_b θ i) x s'
  refine (congrArg (E.A i).red h).trans ?_
  rw [map_sum]
  rfl

/-- The projections are compatible with the transition maps. -/
theorem proj_tr (x : E.A (i ∘ θ)) : (E.hq i).proj (E.reduced i) (E.tr θ i x) =
    E.r θ i ((E.hq (i ∘ θ)).proj (E.reduced (i ∘ θ)) x) := by
  let W : Hom (wittFrob (E.R (i ∘ θ)) (E.reduced (i ∘ θ))) (wittFrob (E.R i) (E.reduced i)) :=
    Hom.ofRingHom (WittVector.map (E.r θ i)) fun x =>
      ((WittVector.frobenius_isPoly p).map (E.r θ i) x).symm
  have hW (w : WittVector p (E.R (i ∘ θ))) : W w = WittVector.map (E.r θ i) w := rfl
  have h : ((E.hq i).wlift (E.reduced i)).comp (E.tr θ i) =
      W.comp ((E.hq (i ∘ θ)).wlift (E.reduced (i ∘ θ))) := by
    refine (E.hq (i ∘ θ)).hom_ext (fun x => ?_) fun s => ?_
    · rw [Hom.bar_comp, Hom.bar_comp, tr_g]
      refine ((E.hq i).lift_g (tau (E.reduced i) (E.z i)) _).trans ?_
      refine Eq.trans ?_ (congrArg W.bar ((E.hq (i ∘ θ)).lift_g
        (tau (E.reduced (i ∘ θ)) (E.z (i ∘ θ))) x)).symm
      obtain ⟨w, rfl⟩ : ∃ w : wittFrob (E.R (i ∘ θ)) (E.reduced (i ∘ θ)),
          (WittVector.constantCoeff : wittFrob (E.R (i ∘ θ)) (E.reduced (i ∘ θ)) →+* _) w = x :=
        WittVector.constantCoeff_surjective p x
      rw [tau_g, Hom.bar_mk, ← Hom.φ_apply, ← tau_g (E.reduced i) (E.z i)]
      exact congrArg (tau (E.reduced i) (E.z i)).g (WittVector.map_coeff _ _ _).symm
    · rw [Hom.comp_apply, Hom.comp_apply, tr_b, Pt.IsUniversal.wlift_b, Pt.IsUniversal.wlift_b]
      refine Eq.trans ?_ (WittVector.map_teichmuller p (E.r θ i) _).symm
      rw [E.r_z]
  have h1 := congrArg (WittVector.constantCoeff : wittFrob (E.R i) (E.reduced i) →+* E.R i)
    (DFunLike.congr_fun h x)
  exact h1.trans (WittVector.map_coeff _ _ _)

end Points

/-- The family of Koszul complexes. -/
def kos : Gdg.Cg.{0} I where
  G i := (E.hq i).kos
  m θ i := mapHom (Prod.map id θ) _ _ _ _ (E.trBar θ i) (E.Dbar_trBar θ i)
  m_id {a} i x := by
    refine LinearMap.congr_fun (TensorProduct.ext' (g := TensorProduct.map (E.trBar id i)
      (lamMap (ZMod p) (Prod.map id id)).toLinearMap) (h := LinearMap.id) (fun n y => ?_)) x
    change E.trBar id i n ⊗ₜ lamMap (ZMod p) (Prod.map id id) y = n ⊗ₜ y
    rw [Prod.map_id, lamMap_id]
    exact congrArg (· ⊗ₜ y) (E.trBar_id i n)
  m_comp {a b c} θ η i x := by
    refine LinearMap.congr_fun (TensorProduct.ext' (g := TensorProduct.map (E.trBar θ i)
      (lamMap (ZMod p) (Prod.map id θ)).toLinearMap ∘ₗ TensorProduct.map (E.trBar η (i ∘ θ))
        (lamMap (ZMod p) (Prod.map id η)).toLinearMap) (h := TensorProduct.map (E.trBar (θ ∘ η) i)
          (lamMap (ZMod p) (Prod.map id (θ ∘ η))).toLinearMap) (fun n y => ?_)) x
    change E.trBar θ i (E.trBar η (i ∘ θ) n) ⊗ₜ
      lamMap (ZMod p) (Prod.map id θ) (lamMap (ZMod p) (Prod.map id η) y) =
        E.trBar (θ ∘ η) i n ⊗ₜ lamMap (ZMod p) (Prod.map id (θ ∘ η)) y
    rw [lamMap_lamMap]
    exact congrArg (· ⊗ₜ _) (E.trBar_comp θ η i n)

/-- The family of de Rham complexes. -/
def dR : Gdg.Cg.{0} I where
  G i := drC (ZMod p) (E.R i)
  m θ i := drMap (E.r θ i)
  m_id i x := by
    have h : E.r id i = RingHom.id _ := RingHom.ext (E.r_id i)
    exact (congrArg (fun f => (drMap (p := p) f).f x) h).trans (drMap_id x)
  m_comp θ η i x := by
    refine (drMap_comp _ _ x).trans ?_
    have h : (E.r θ i).comp (E.r η (i ∘ θ)) = E.r (θ ∘ η) i := RingHom.ext (E.r_comp θ η i)
    exact congrArg (fun f => (drMap (p := p) f).f x) h

/-- The family of the reductions modulo `p`, in degree zero. -/
def red0 : Gdg.Cg.{0} I where
  G i := Gdg.deg0 (Bar p (E.A i))
  m θ i := Gdg.Hom.deg0 (E.trBar θ i).toAddMonoidHom
  m_id i := E.trBar_id i
  m_comp θ η i := E.trBar_comp θ η i

/-- The comparison with the de Rham complexes. -/
def phiMap : Gdg.Cg.Map E.kos E.dR where
  φ i := (E.hq i).phiHom (E.reduced i) (E.defect i)
  φ_m {a b} θ i x := by
    let g : ExteriorAlgebra (E.R (i ∘ θ)) Ω[E.R (i ∘ θ)⁄ZMod p] →ₗ[ZMod p]
        ExteriorAlgebra (E.R i) Ω[E.R i⁄ZMod p] :=
      AddMonoidHom.toZModLinearMap p (drRingHom (p := p) (E.r θ i)).toAddMonoidHom
    refine LinearMap.congr_fun (TensorProduct.ext'
      (g := (E.hq i).phi (E.reduced i) ∘ₗ TensorProduct.map (E.trBar θ i)
      (lamMap (ZMod p) (Prod.map id θ)).toLinearMap)
        (h := g ∘ₗ (E.hq (i ∘ θ)).phi (E.reduced (i ∘ θ))) (fun n y => ?_)) x
    obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective n
    change (E.hq i).phi (E.reduced i) ((E.A i).red (E.tr θ i n) ⊗ₜ
      lamMap (ZMod p) (Prod.map id θ) y) = drRingHom (E.r θ i)
        ((E.hq (i ∘ θ)).phi (E.reduced (i ∘ θ)) ((E.A (i ∘ θ)).red n ⊗ₜ y))
    rw [Pt.IsUniversal.phi_tmul, Pt.IsUniversal.phi_tmul, Pt.IsUniversal.projBar_red,
      Pt.IsUniversal.projBar_red, drRingHom, ExteriorAlgebra.mapₛₗ_smul, proj_tr]
    congr 1
    let g' : ExteriorAlgebra (E.R (i ∘ θ)) Ω[E.R (i ∘ θ)⁄ZMod p] →ₐ[ZMod p]
        ExteriorAlgebra (E.R i) Ω[E.R i⁄ZMod p] :=
      { drRingHom (p := p) (E.r θ i) with
        commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod
          ((drRingHom (p := p) (E.r θ i)).comp (algebraMap (ZMod p) _)) (algebraMap (ZMod p) _)) r }
    have h : (dzLam (E.z i)).comp (lamMap (ZMod p) (Prod.map id θ)) =
        g'.comp (dzLam (E.z (i ∘ θ))) := lam_hom_ext fun s => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, lamMap_e, dzLam_e, dzLam_e]
      refine Eq.trans ?_ (drRingHom_ι_D (E.r θ i) _).symm
      rw [E.r_z]
    exact AlgHom.congr_fun h y

/-- The projection onto degree zero. -/
def augMap : Gdg.Cg.Map E.kos E.red0 where
  φ {a} i :=
    { f := (aug (ZMod p) (Bar p (E.A i)) (S × Fin (a + 1))).toAddMonoidHom
      f_mem := fun _ _ hx h => aug_mem h hx
      f_d := aug_dd (E.hq i).Dbar }
  φ_m θ i x := aug_map (E.trBar θ i) (Prod.map id θ) x

/-- The operators which kill the basis vectors attached to the first entries of a tuple. -/
private def trunc : E.kos.Trunc where
  P {a} i n := (killK (F := ZMod p) (Bar p (E.A i))
    (fun s : S × Fin (a + 1) => (s.2 : ℕ) < n)).toAddMonoidHom
  P_zero _ x := killK_none (fun _ => Nat.not_lt_zero _) x
  P_mem _ _ _ _ hx := killK_mem _ hx
  P_m θ i _ _ h x := killK_map (E.trBar θ i) (Prod.map id θ) _ _ (fun s => h s.2) x
  P_comm _ _ _ x := killK_comm _ _ x

private theorem trunc_top {a : ℕ} (i : Fin (a + 1) → I) (x : (E.kos.G i).M) :
    E.trunc.P i (a + 1) x = (aug (ZMod p) (Bar p (E.A i)) (S × Fin (a + 1)) x ⊗ₜ[ZMod p] 1 :
      Bar p (E.A i) ⊗[ZMod p] Lam (ZMod p) (S × Fin (a + 1))) :=
  killK_all (fun s => s.2.isLt) x

/-- For a `FrameSystem`, projection onto degree zero induces a quasi-isomorphism of total Čech
complexes. -/
theorem aug_qi : E.augMap.seq.tot.QI := by
  refine Gdg.Seq.qi_project E.augMap.seq
    (fun a y i => (y i ⊗ₜ[ZMod p] 1 : Bar p (E.A i) ⊗[ZMod p] Lam (ZMod p) (S × Fin (a + 1))))
    (fun a k y hy i => ?_) (fun a y => funext fun i => ?_) (fun x hFx hx => ?_)
    (fun a k y hy hFy hyd => ?_) fun k => ⟨k.toNat, fun a ha x hx => ?_⟩
  · exact tmul_one_mem (hy i)
  · exact aug_tmul_one (N := Bar p (E.A i)) (y i)
  · refine E.trunc.exact_zero x hx fun i => ?_
    rw [trunc_top]
    exact tmul_one_eq_zero (congrFun hFx i)
  · have h (i : Fin (a + 2) → I) : E.trunc.P i (a + 2) (y i) = 0 := by
      rw [trunc_top]
      exact tmul_one_eq_zero (congrFun hFy i)
    refine ⟨E.trunc.ho a y, E.trunc.ho_mem a k y hy, funext fun i => ?_, E.trunc.exact a y hyd h⟩
    have h1 := E.trunc.P_ho a y h i
    rw [trunc_top] at h1
    have h2 := congrArg (aug (ZMod p) (Bar p (E.A i)) (S × Fin (a + 1))) h1
    exact (aug_tmul_one (N := Bar p (E.A i)) _).symm.trans (h2.trans (map_zero _))
  · exact funext fun i => H_neg (by omega) (hx i)

/-- For a frame system, the comparison from the Koszul complexes to the de Rham complexes induces a
quasi-isomorphism of total Čech complexes. -/
theorem phi_tot_qi : E.phiMap.seq.tot.QI := E.phiMap.qi fun i => E.phi_qi i

/-- **The comparison.** For a `FrameSystem` with finite coordinate set, the Čech complex of the
universal framed-point rings modulo `p` and the total Čech complex of the de Rham complexes have
additively isomorphic cohomology in each degree. -/
def equiv (k : ℤ) : E.red0.seq.tot.Coh k ≃+ E.dR.seq.tot.Coh k :=
  ((E.aug_qi).equiv _ k).symm.trans ((E.phi_tot_qi).equiv _ k)

end FrameSystem

end MathlibExt.CrystallineComparison.Internal

end
