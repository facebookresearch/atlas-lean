/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Strong components in an orientation between successive levels

In a finite graph oriented completely between each pair of consecutive levels, every strong
component lies on at most two consecutive levels if no directed four-cycle uses three levels.
The result concerns closed walks, so it also applies when a walk revisits its middle vertices.

## References

* [M. Guay-Paquet, A. H. Morales and E. Rowland, *Structure and enumeration of (3+1)-free
  posets* (§2.2, Lemma 2.18)][guayPaquetMoralesRowland2013].
-/

namespace StanleyStembridge.Levels

variable {V : Type*}

private def walk (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, E x z ∧ walk E k z y

private theorem walk_append {E : V → V → Prop} {i j : ℕ} {x y z : V}
    (p : walk E i x y) (q : walk E j y z) : walk E (i + j) x z := by
  induction i generalizing x with
  | zero => cases (show x = y from p); simpa using q
  | succ i ih =>
    obtain ⟨t, h, pt⟩ := p
    rw [Nat.succ_add]
    exact ⟨t, h, ih pt⟩

private theorem walk_snoc {E : V → V → Prop} {i : ℕ} {x y z : V}
    (p : walk E i x y) (e : E y z) : walk E (i + 1) x z :=
  walk_append p (show walk E 1 y z from ⟨z, e, rfl⟩)

private theorem walk_unsnoc {E : V → V → Prop} {i : ℕ} {x y : V} (p : walk E (i + 1) x y) :
    ∃ t, walk E i x t ∧ E t y := by
  induction i generalizing x with
  | zero => obtain ⟨t, ht, rfl⟩ := p; exact ⟨x, rfl, ht⟩
  | succ i ih =>
    obtain ⟨t, ht, pt⟩ := p
    obtain ⟨u, pu, hu⟩ := ih pt
    exact ⟨u, ⟨t, ht, pu⟩, hu⟩

private def risingAt (E : V → V → Prop) (l : V → ℕ) (k : ℕ) (z : V) : Prop :=
  ∃ x y, E x y ∧ E y z ∧ l y = l x + 1 ∧ l z = l y + 1 ∧ walk E k z x

private theorem extract_rise {E : V → V → Prop} {l : V → ℕ}
    (hs : ∀ {u v}, E u v → l u + 1 = l v ∨ l v + 1 = l u)
    {i j : ℕ} {x y : V} (p : walk E i x y) (q : walk E j y x) (hgap : l x + 2 ≤ l y) :
    ∃ k z, k + 2 = i + j ∧ risingAt E l k z := by
  induction i using Nat.strong_induction_on generalizing x j with
  | ind i ih =>
    cases i with
    | zero => cases (show x = y from p); omega
    | succ i =>
      obtain ⟨u, hxu, pu⟩ := p
      rcases hs hxu with hu | hu
      · cases i with
        | zero => cases (show u = y from pu); omega
        | succ i =>
          obtain ⟨v, huv, pv⟩ := pu
          rcases hs huv with hv | hv
          · exact ⟨i + j, v, by omega, x, u, hxu, huv, hu.symm, hv.symm, walk_append pv q⟩
          · obtain ⟨k, z, hk, hz⟩ := ih i (by omega) pv (walk_snoc (walk_snoc q hxu) huv) (by omega)
            exact ⟨k, z, by omega, hz⟩
      · obtain ⟨k, z, hk, hz⟩ := ih i (by omega) pu (walk_snoc q hxu) (by omega)
        exact ⟨k, z, by omega, hz⟩

private theorem exclude_shortest {E : V → V → Prop} {l : V → ℕ}
    (hs : ∀ {u v}, E u v → l u + 1 = l v ∨ l v + 1 = l u)
    (hc : ∀ {u v}, l v = l u + 1 → E u v ∨ E v u)
    (hf : ∀ {a b c d}, E a b → E b c → E c d → E d a →
      l b = l a + 1 → l c = l b + 1 → False)
    {k : ℕ} {z : V} (hz : risingAt E l k z)
    (hmax : ∀ v, risingAt E l k v → l v ≤ l z)
    (short : ∀ {u v i j}, walk E i u v → walk E j v u → i + j ≤ k + 1 → l v ≤ l u + 1) :
    False := by
  obtain ⟨x, y, hxy, hyz, h₁, h₂, p⟩ := hz
  cases k with
  | zero => cases (show z = x from p); omega
  | succ j =>
    obtain ⟨d, hzd, rest⟩ := p
    have hdown : l d + 1 = l z := (hs hzd).resolve_left fun hup => by
      have hd := hmax d ⟨y, z, hyz, hzd, h₂, hup.symm, walk_snoc rest hxy⟩
      omega
    have hxd : E x d := (hc (show l d = l x + 1 by omega)).resolve_right
      (fun hdx => hf hxy hyz hzd hdx h₁ h₂)
    cases j with
    | zero => cases (show d = x from rest); omega
    | succ i =>
      obtain ⟨t, pt, htx⟩ := walk_unsnoc rest
      have htd := short (show walk E 2 t d from ⟨x, htx, d, hxd, rfl⟩) pt (by omega)
      have ht : l t = l x + 1 := by rcases hs htx with h | h <;> omega
      have htz : E t z := (hc (show l z = l t + 1 by omega)).resolve_right
        (fun hzt => hf hxy hyz hzt htx h₁ h₂)
      cases i with
      | zero => cases (show d = t from pt); exact hf hxy hyz hzd htx h₁ h₂
      | succ i =>
        obtain ⟨v, hdv, pv⟩ := pt
        have h₃ := short (show walk E 2 x v from ⟨d, hxd, v, hdv, rfl⟩)
          (walk_snoc pv htx) (by omega)
        have h₄ := short (walk_snoc pv htz)
          (show walk E 2 z v from ⟨d, hzd, v, hdv, rfl⟩) (by omega)
        rcases hs hdv with h | h <;> omega

private theorem exists_walk {E : V → V → Prop} {u v : V} (h : Relation.ReflTransGen E u v) :
    ∃ n, walk E n u v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih => obtain ⟨k, p⟩ := ih; exact ⟨k + 1, walk_snoc p h⟩

/-- In a finite orientation between neighboring levels, suppose each cross-level pair is joined
and there is no directed four-cycle beginning with two upward edges. If `u` and `v` are
mutually reachable, `v` lies at most one level above `u`. -/
public theorem level_le_succ_of_mutually_reachable [Finite V] {E : V → V → Prop} {l : V → ℕ}
    (hstep : ∀ {x y}, E x y → l x + 1 = l y ∨ l y + 1 = l x)
    (hjoin : ∀ {x y}, l y = l x + 1 → E x y ∨ E y x)
    (hfour : ∀ {a b c d}, E a b → E b c → E c d → E d a →
      l b = l a + 1 → l c = l b + 1 → False)
    {u v : V} (huv : Relation.ReflTransGen E u v) (hvu : Relation.ReflTransGen E v u) :
    l v ≤ l u + 1 := by
  classical
  let enumeration : Fintype V := Fintype.ofFinite V
  by_contra hn
  obtain ⟨i, p⟩ := exists_walk huv
  obtain ⟨j, q⟩ := exists_walk hvu
  obtain ⟨k, z, _, hz⟩ :=
    extract_rise (E := E) (l := l) (i := i) (j := j) (x := u) (y := v) hstep p q (by omega)
  have hex : ∃ n, ∃ w, risingAt E l n w := ⟨k, z, hz⟩
  let m := Nat.find hex
  let S := Finset.univ.filter (risingAt E l m)
  have hmem (w : V) : w ∈ S ↔ risingAt E l m w := by simp [S]
  obtain ⟨w, hw⟩ := Nat.find_spec hex
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S l ⟨w, (hmem w).mpr hw⟩
  apply exclude_shortest (E := E) (l := l) (k := m) (z := v) hstep hjoin hfour ((hmem v).mp hv)
    (fun t ht => hmax t ((hmem t).mpr ht))
  intro a b i j path back hlen
  by_contra hgap
  obtain ⟨s, t, he, ht⟩ := extract_rise (E := E) (l := l) hstep path back
    (show l a + 2 ≤ l b by omega)
  have hmin : m ≤ s := Nat.find_min' hex ⟨t, ht⟩
  omega

end StanleyStembridge.Levels
