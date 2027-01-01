/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic

/-!
# The unramified cyclic towers over the first twenty-five octics
-/

namespace OcticTowers
open Finset NumberField
private abbrev I :=
  Fin 25

private def D : I → ℕ :=
  ![3 ^ 8 * 7 ^ 8, 2 ^ 6 * 3 ^ 4 * 53 ^ 4, 2 ^ 16 * 29 ^ 4, 2 ^ 6 * 3 ^ 4 * 59 ^ 4,
    3 ^ 6 * 97 ^ 4, 2 ^ 6 * 3 ^ 6 * 11 ^ 6, 3 ^ 4 * 5 ^ 4 * 11 ^ 6, 2 ^ 16 * 11 ^ 6,
    3 ^ 6 * 113 ^ 4, 2 ^ 8 * 3 ^ 4 * 7 ^ 8, 2 ^ 6 * 3 ^ 6 * 43 ^ 4, 2 ^ 6 * 5 ^ 4 * 7 ^ 8,
    3 ^ 4 * 239 ^ 4, 2 ^ 6 * 3 ^ 6 * 7 ^ 8, 2 ^ 6 * 5 ^ 6 * 23 ^ 4,
    2 ^ 8 * 5 ^ 4 * 11 ^ 6, 2 ^ 6 * 3 ^ 8 * 29 ^ 4, 2 ^ 8 * 11 ^ 4 * 17 ^ 4,
    2 ^ 16 * 7 ^ 8, 2 ^ 16 * 7 ^ 8, 2 ^ 16 * 7 ^ 8, 7 ^ 8 * 17 ^ 4, 2 ^ 8 * 211 ^ 4,
    2 ^ 4 * 7 ^ 4 * 61 ^ 4, 2 ^ 6 * 317 ^ 4]

private def h : I → ℕ :=
  ![4, 4, 1, 4, 2, 6, 4, 1, 2, 2, 2, 2, 4, 2, 8, 2, 4, 2, 2, 1, 2, 2, 4, 4, 6]

private def degree : Fin 5 → ℕ :=
  ![2, 3, 4, 6, 8]

private def counts : Fin 5 → ℕ :=
  ![22, 2, 9, 2, 1]

private def winner : Fin 5 → I :=
  ![0, 5, 0, 5, 14]

private lemma uniqueIndex {G : Type*} [Group G] [Finite G] [IsCyclic G] (m : ℕ)
    (d : m ∣ Nat.card G) : ∃! H : Subgroup G, H.index = m := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  have o : orderOf g = Nat.card G := by rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  let H := Subgroup.zpowers (g ^ (m : ℤ))
  have idx : H.index = m := by
    rw [Subgroup.index_zpowers_zpow hg, o]
    change m.gcd (Nat.card G) = m; exact Nat.gcd_eq_left d
  exact ⟨H, idx, fun K hk => IsCyclic.subgroup_eq_iff_index_eq.mpr (hk.trans idx.symm)⟩

private noncomputable def classEquiv {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (m : ℕ) : { H : Subgroup G // H.index = m } ≃ PLift (m ∣ Nat.card G)
    where
  toFun H := ⟨H.prop ▸ H.val.index_dvd_card⟩
  invFun d := ⟨(uniqueIndex m d.down).choose, (uniqueIndex m d.down).choose_spec.1⟩
  left_inv
    H :=
    Subtype.ext
      (IsCyclic.subgroup_eq_iff_index_eq.mpr
        ((uniqueIndex (G := G) m (H.prop ▸ H.val.index_dvd_card)).choose_spec.1.trans
          H.prop.symm))
  right_inv _ := Subsingleton.elim ..

private noncomputable def window {B : Type*} (K : B → Type*) [∀ b, Field (K b)]
    [∀ b, NumberField (K b)] (T : B → ℕ → Type*)
    (e : ∀ b m, T b m ≃ { H : Subgroup (ClassGroup (𝓞 (K b))) // H.index = m }) (b : B)
    (cyc : IsCyclic (ClassGroup (𝓞 (K b)))) (m : ℕ) :
    T b m ≃ PLift (m ∣ Nat.card (ClassGroup (𝓞 (K b)))) := by
  exact (e b m).trans (classEquiv m)

private lemma tab (m : ℕ) (hm : 1 < m) :
    ((univ.filter (fun i : I => m ∣ h i)).Nonempty ↔ ∃ j : Fin 5, m = degree j) := by
  have mx : ∀ i : I, h i ≤ 8 ∧ 0 < h i := by decide +kernel
  by_cases bound : m ≤ 8
  · interval_cases m <;>
      first
      | omega
      | decide +kernel
  · constructor
    · rintro ⟨i, hi⟩; have := Nat.le_of_dvd (mx i).2 (mem_filter.mp hi).2
      have : h i ≤ 8 := (mx i).1; omega
    · rintro ⟨j, rfl⟩
      exact (bound ((by decide +kernel : ∀ j : Fin 5, degree j ≤ 8) j)).elim

private lemma table (j : Fin 5) :
    ((univ.filter (fun i : I => degree j ∣ h i)).card = counts j) ∧
      degree j ∣ h (winner j) ∧
        D (winner j) < 30 ^ 8 ∧
          ∀ i : I, degree j ∣ h i → i ≠ winner j → D (winner j) < D i :=
  by revert j; decide +kernel

private noncomputable def markedEquiv {B : Type*} (idx : I → B) (K : B → Type*)
    [∀ b, Field (K b)] [∀ b, NumberField (K b)] (T : B → ℕ → Type*)
    (e : ∀ b m, T b m ≃ { H : Subgroup (ClassGroup (𝓞 (K b))) // H.index = m })
    (cyc : ∀ i, IsCyclic (ClassGroup (𝓞 (K (idx i)))))
    (cl : ∀ i, Nat.card (ClassGroup (𝓞 (K (idx i)))) = h i) (m : ℕ) :
    (Σ i : I, T (idx i) m) ≃ { i : I // m ∣ h i } := by
  let f (i : I) : T (idx i) m ≃ PLift (m ∣ h i) :=
    (window K T e (idx i) (cyc i) m).trans (Equiv.cast (by rw [cl i]))
  exact
    { toFun := fun ⟨i, z⟩ => ⟨i, (f i z).down⟩,
      invFun := fun z => ⟨z.val, (f z.val).symm ⟨z.prop⟩⟩,
      left_inv := by
        rintro ⟨i, z⟩
        exact congrArg (Sigma.mk i) ((f i).symm_apply_apply z),
      right_inv := fun _ => rfl }

private lemma minima {B : Type*} (idx : I → B) (K : B → Type*) [∀ b, Field (K b)]
    [∀ b, NumberField (K b)] (T : B → ℕ → Type*)
    (e : ∀ b m, T b m ≃ { H : Subgroup (ClassGroup (𝓞 (K b))) // H.index = m })
    (cyc : ∀ i, IsCyclic (ClassGroup (𝓞 (K (idx i)))))
    (cl : ∀ i, Nat.card (ClassGroup (𝓞 (K (idx i)))) = h i) (d : B → ℕ)
    (dtab : ∀ i, d (idx i) = D i) (exhaust : ∀ b, d b ≤ 30 ^ 8 → ∃ i, idx i = b)
    (j : Fin 5) :
    ∃! z : Σ b : B, T b (degree j), d z.1 ^ (degree j) ≤ D (winner j) ^ (degree j) := by
  obtain ⟨_, ok, cut, lt⟩ := table j; let w := winner j; let m := degree j
  have mp : 0 < m := (by decide +kernel : ∀ j : Fin 5, 0 < degree j) j
  let t0 := window K T e (idx w) (cyc w) m
  have yes : m ∣ Nat.card (ClassGroup (𝓞 (K (idx w)))) := by rw [cl]; exact ok
  refine ⟨⟨idx w, t0.symm ⟨yes⟩⟩, ?_, ?_⟩
  · change d (idx w) ^ m ≤ _; rw [dtab]
  · rintro ⟨b, t⟩ le
    have l : d b ≤ D w := by
      by_contra! n
      exact (not_lt_of_ge le) (Nat.pow_lt_pow_left n mp.ne')
    obtain ⟨i, rfl⟩ := exhaust b (l.trans cut.le)
    have good : degree j ∣ h i := by
      rw [← cl i]
      exact (window K T e (idx i) (cyc i) _ t).down
    have eq : i = w := by
      by_contra n; have bad := lt i good n; rw [dtab] at l
      exact (not_lt_of_ge l) bad
    subst i; apply congrArg (Sigma.mk (idx w)); apply t0.injective
    exact Subsingleton.elim ..

/-- **Unramified cyclic towers over the first twenty-five octics.**
Consider octic fields with projective special linear group at seven. Use
the complete list of bases of absolute discriminant at most $30^8$ and
their ordinary cyclic class groups. Take $T$ to count everywhere-unramified
abelian extensions over each marked base. In the window all are cyclic, so the global
minima found there also minimise among cyclic extensions.
The Hilbert class field correspondence identifies towers of relative
degree $m$ with subgroups of index $m$. For an everywhere-unramified
tower the absolute discriminant upstairs is the $m$th power of the base
discriminant.

In relative degrees $2,3,4,6,8$ the counts in the window are $22,2,9,2,1$; no other nontrivial
degree occurs there. The least discriminant at each of the five degrees is unique even without the
cutoff. The minimizing base discriminants are $21^8$ for degrees two and four, $2^63^611^6$ for
three and six, and $2^65^623^4$ for eight. The first base is the octic defined by
$X^8-4X^7+7X^6-7X^5+7X^4-7X^3+7X^2+5X+1$.

Source: J. W. Jones and D. P. Roberts, [Mixed degree number field computations](https://arxiv.org/pdf/1602.09119#page=9),
Theorem 1 and §4.2, Table 3, pp. 7–10. The octic list and class groups
are inputs; the degree profile and the five tower minima are derived here. -/
public theorem unramified_cyclic_tower_minima_over_the_first_twenty_five_octics :
    let H : Fin 25 → ℕ :=
      ![4, 4, 1, 4, 2, 6, 4, 1, 2, 2, 2, 2, 4, 2, 8, 2, 4, 2, 2, 1, 2, 2, 4, 4, 6]
    let disc : Fin 25 → ℕ :=
      ![3 ^ 8 * 7 ^ 8, 2 ^ 6 * 3 ^ 4 * 53 ^ 4, 2 ^ 16 * 29 ^ 4, 2 ^ 6 * 3 ^ 4 * 59 ^ 4,
        3 ^ 6 * 97 ^ 4, 2 ^ 6 * 3 ^ 6 * 11 ^ 6, 3 ^ 4 * 5 ^ 4 * 11 ^ 6, 2 ^ 16 * 11 ^ 6,
        3 ^ 6 * 113 ^ 4, 2 ^ 8 * 3 ^ 4 * 7 ^ 8, 2 ^ 6 * 3 ^ 6 * 43 ^ 4,
        2 ^ 6 * 5 ^ 4 * 7 ^ 8, 3 ^ 4 * 239 ^ 4, 2 ^ 6 * 3 ^ 6 * 7 ^ 8,
        2 ^ 6 * 5 ^ 6 * 23 ^ 4, 2 ^ 8 * 5 ^ 4 * 11 ^ 6, 2 ^ 6 * 3 ^ 8 * 29 ^ 4,
        2 ^ 8 * 11 ^ 4 * 17 ^ 4, 2 ^ 16 * 7 ^ 8, 2 ^ 16 * 7 ^ 8, 2 ^ 16 * 7 ^ 8,
        7 ^ 8 * 17 ^ 4, 2 ^ 8 * 211 ^ 4, 2 ^ 4 * 7 ^ 4 * 61 ^ 4, 2 ^ 6 * 317 ^ 4]
    let deg : Fin 5 → ℕ := ![2, 3, 4, 6, 8]
    let w : Fin 5 → Fin 25 := ![0, 5, 0, 5, 14]
    ∀ (B : Type*) (idx : Fin 25 → B),
      Function.Injective idx →
        ∀ (K : B → Type*) [∀ b, Field (K b)] [∀ b, NumberField (K b)],
          (∀ i, (NumberField.discr (K (idx i))).natAbs = disc i) →
            (∀ b, (NumberField.discr (K b)).natAbs ≤ 30 ^ 8 → ∃ i, idx i = b) →
              (∀ i, Nat.card (ClassGroup (𝓞 (K (idx i)))) = H i) →
                (∀ i, IsCyclic (ClassGroup (𝓞 (K (idx i))))) →
                  ∀ (T : B → ℕ → Type*)
                    (_hilbert :
                      ∀ b m,
                        T b m ≃ { J : Subgroup (ClassGroup (𝓞 (K b))) // J.index = m })
                    (up : ∀ b m, T b m → ℕ),
                    (∀ b m t, up b m t = (NumberField.discr (K b)).natAbs ^ m) →
                      (∀ m : ℕ,
                          1 < m →
                            (Nonempty (Σ i : Fin 25, T (idx i) m) ↔
                              ∃ j : Fin 5, m = deg j)) ∧
                        ∀ j : Fin 5,
                          Nat.card (Σ i : Fin 25, T (idx i) (deg j)) =
                              (![22, 2, 9, 2, 1] : Fin 5 → ℕ) j ∧
                            (NumberField.discr (K (idx (w j)))).natAbs =
                                (![21 ^ 8, 2 ^ 6 * 3 ^ 6 * 11 ^ 6, 21 ^ 8,
                                      2 ^ 6 * 3 ^ 6 * 11 ^ 6, 2 ^ 6 * 5 ^ 6 * 23 ^ 4] :
                                    Fin 5 → ℕ)
                                  j ∧
                              (∃! z : Σ b : B, T b (deg j),
                                  up z.1 (deg j) z.2 ≤ disc (w j) ^ (deg j)) ∧
                                (∀ z : Σ b : B, T b (deg j),
                                  up z.1 (deg j) z.2 ≤ disc (w j) ^ (deg j) →
                                    z.1 = idx (w j)) := by
  classical
  intro _ _ _ _ B idx _ K _ _ dtab exh cl cyc T e up eq
  let d (b : B) := (NumberField.discr (K b)).natAbs
  have dt : ∀ i, d (idx i) = D i := dtab
  have hc : ∀ i, Nat.card (ClassGroup (𝓞 (K (idx i)))) = h i := cl
  constructor
  · intro m hm; change _ ↔ ∃ j : Fin 5, m = degree j; rw [← tab m hm]; constructor
    · rintro ⟨z⟩; let i := (markedEquiv idx K T e cyc hc m) z
      exact ⟨i.val, mem_filter.mpr ⟨mem_univ _, i.prop⟩⟩
    · rintro ⟨i, v⟩
      exact ⟨(markedEquiv idx K T e cyc hc m).symm ⟨i, (mem_filter.mp v).2⟩⟩
  · intro j; have ct := Nat.card_congr (markedEquiv idx K T e cyc hc (degree j))
    rw [Nat.card_eq_fintype_card (α := { i : I // degree j ∣ h i }),
      Fintype.card_subtype] at ct
    refine ⟨ct.trans (table j).1, ?_, ?_, ?_⟩
    · change d (idx (winner j)) = _; rw [dt]
      exact
        (by decide +kernel :
            ∀ j : Fin 5,
              D (winner j) =
                (![21 ^ 8, 2 ^ 6 * 3 ^ 6 * 11 ^ 6, 21 ^ 8, 2 ^ 6 * 3 ^ 6 * 11 ^ 6,
                      2 ^ 6 * 5 ^ 6 * 23 ^ 4] :
                    Fin 5 → ℕ)
                  j)
          j
    · simp only [eq]; exact minima idx K T e cyc hc d dt exh j
    · rintro ⟨b, t⟩ le; rw [eq] at le
      have pos : 0 < degree j := (by decide +kernel : ∀ j : Fin 5, 0 < degree j) j
      have l : d b ≤ D (winner j) := by
        by_contra! no
        exact (not_lt_of_ge le) (Nat.pow_lt_pow_left no pos.ne')
      obtain ⟨i, rfl⟩ := exh b (l.trans (table j).2.2.1.le)
      have good : degree j ∣ h i := by
        rw [← hc]
        exact (window K T e (idx i) (cyc i) _ t).down
      have win : i = winner j := by
        by_contra no; have bad := (table j).2.2.2 i good no
        rw [dt] at l; omega
      exact congrArg idx win


end OcticTowers
