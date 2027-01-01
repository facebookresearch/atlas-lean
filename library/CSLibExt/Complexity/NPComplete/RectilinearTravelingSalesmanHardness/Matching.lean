/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestFirstReturn
import Mathlib.Data.Fintype.Card

/-!
# Contracting paths between alternating matchings

Fix the permutation `p` obtained with all wheels off. Mark one endpoint of each pair
by an embedding `e` of the slots. At a marked point `e i` the other possible outgoing
edge leads to `p (e (w i))`, where `w` rotates the slots of each wheel. The two steps
after a mark are unmarked. In particular the first interior point of each path has
only two neighbors. A spanning cycle must use both, so it can be oriented consistently
even though contacts are undirected.

The return permutation on marks is `c`. A choice of wheel matchings changes this to
`c * a` on marked points, or `a * c` on the opposite endpoints of the matching edges.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Equiv Equiv.Perm
open Cslib.Complexity.PermutationConsensus.ClosestSearch

variable {V S : Type*} {p u : Perm V} {e : S ↪ V} {w c a : Perm S}

/-- If a permutation `a` on a finite set can only fix a point or advance it by `w`, then
on each entire orbit of `w` it either fixes all points or advances all of them. -/
public theorem matching_on_orbit [Finite S] (ha : ∀ i, a i = i ∨ a i = w i) (i : S) :
    (∀ j, w.SameCycle i j → a j = j) ∨ ∀ j, w.SameCycle i j → a j = w j := by
  have propagate (x y : S) (hx : a x = w x) (hxy : w.SameCycle x y) : a y = w y := by
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ha (w ((w ^ n) x)) with hf | h
      · have he := a.injective (ih.trans hf.symm)
        exact hf.trans (congrArg w he)
      · exact h
  by_cases h : a i = w i
  · exact .inr (propagate i · h ·)
  · exact .inl fun j hj => (ha j).resolve_right fun hj' => h (propagate j i hj' hj.symm)

-- At least three points are needed for two distinct neighbors at every visit.
private theorem no_backtrack [Fintype V] (hu : u.IsCycleOn Set.univ)
    (hn : 3 ≤ Fintype.card V) (x : V) : u (u x) ≠ x := by
  have hc : u.IsCycleOn (↑(Finset.univ : Finset V) : Set V) := by simpa
  intro he
  have hd := (hc.pow_apply_eq (Finset.mem_univ x) (n := 2)).mp (by simpa [sq] using he)
  rw [Finset.card_univ] at hd
  exact (Nat.not_le_of_lt hn) (Nat.le_of_dvd (by decide) hd)

-- Once one edge is oriented forward, the spanning cycle forces every edge forward.
private theorem forward_of_step [Fintype V] (hn : 3 ≤ Fintype.card V)
    (hgap : ∀ i, p (e i) ∉ Set.range e ∧ p (p (e i)) ∉ Set.range e)
    (hc : u.IsCycleOn Set.univ)
    (hstep : ∀ x, (u x = p x ∨ u x = p (w.viaEmbedding e x)) ∨
      (x = p (u x) ∨ x = p (w.viaEmbedding e (u x)))) (x : V)
    (hx : u x = p x ∨ u x = p (w.viaEmbedding e x)) :
    ∀ y, u y = p y ∨ u y = p (w.viaEmbedding e y) := by
  let D (b d : V) := d = p b ∨ d = p (w.viaEmbedding e b)
  have out {b d : V} (hb : b ∉ Set.range e) (hd : D b d) : d = p b := by
    simpa [D, viaEmbedding_apply_of_notMem _ e b hb] using hd
  have into {b d : V} (hb : b ∉ Set.range e) (hd : D d (p b)) : b = d := by
    rcases hd with h | h
    · exact p.injective h
    · exact (w.viaEmbedding e).injective
        ((viaEmbedding_apply_of_notMem w e b hb).trans (p.injective h))
  -- The point p b is internal, so the cycle must use the edge between b and p b.
  have forced (b : V) (hb : b ∉ Set.range e) (hb' : p b ∉ Set.range e) :
      u b = p b ∨ u (p b) = b := by
    rcases hstep (p b) with hf | hr
    · have prev := hstep (u.symm (p b))
      rw [u.apply_symm_apply] at prev
      rcases prev with hf' | hr'
      · exact .inl ((congrArg u (into hb hf')).trans (u.apply_symm_apply _))
      · have he : u (p b) = u.symm (p b) := (out hb' hf).trans (out hb' hr').symm
        exact (no_backtrack hc hn (p b) ((congrArg u he).trans (u.apply_symm_apply _))).elim
    · exact .inr (into hb hr).symm
  have step (b : V) (hb : D b (u b)) : D (u b) (u (u b)) := by
    refine (hstep (u b)).resolve_right fun hr => ?_
    -- Two different incoming edges would have to meet immediately after a mark.
    have he : p (p.symm (u b)) = u b := p.apply_symm_apply _
    by_cases hm : p.symm (u b) ∈ Set.range e
    · obtain ⟨i, hi⟩ := hm
      have hi' := (congrArg p hi).trans he
      have ⟨h₁, h₂⟩ := hgap i
      rw [hi'] at h₁ h₂
      have hbad : ¬ D (p (u b)) (u b) := fun h =>
        h₂ ⟨i, p.injective (hi'.trans (out h₂ h))⟩
      rcases forced (u b) h₁ h₂ with h | h
      · exact hbad (by rwa [← h])
      · have heq : p (u b) = b := u.injective h
        exact hbad (by rwa [heq])
    · have h₁ := into hm (d := b) (by rwa [he])
      have h₂ := into hm (d := u (u b)) (by rwa [he])
      exact no_backtrack hc hn b (h₂.symm.trans h₁)
  intro y
  obtain ⟨n, rfl⟩ := (hc.2 (Set.mem_univ x) (Set.mem_univ y)).exists_nat_pow_eq
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact step _ ih

-- Restrict an oriented tour to its matching edges. Injectivity makes the slot map bijective.
private theorem factor_matching [Finite S]
    (h : ∀ x, u x = p x ∨ u x = p (w.viaEmbedding e x)) :
    ∃ a : Perm S, (∀ i, a i = i ∨ a i = w i) ∧ u = p * a.viaEmbedding e := by
  have pick (i : S) : ∃ j, (j = i ∨ j = w i) ∧ u (e i) = p (e j) := by
    rcases h (e i) with he | he
    · exact ⟨i, .inl rfl, he⟩
    · rw [viaEmbedding_apply] at he
      exact ⟨w i, .inr rfl, he⟩
  choose f hf hk using pick
  have hi : Function.Injective f := by
    intro i j hij
    apply e.injective
    apply u.injective
    rw [hk, hk, hij]
  let a := Equiv.ofBijective f hi.bijective_of_finite
  refine ⟨a, hf, Perm.ext fun x => ?_⟩
  rw [Perm.mul_apply]
  by_cases hx : x ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hx
    rw [viaEmbedding_apply]
    exact hk i
  · rw [viaEmbedding_apply_of_notMem _ _ _ hx]
    simpa [viaEmbedding_apply_of_notMem _ _ _ hx] using h x

/-- Extend `hits_viaEmbedding_of_full` to permutations with a mark on each orbit
by following unchanged successors until the first mark. -/
private theorem hit_after_matching [Finite V] (a : Perm S)
    (hit : ∀ x, ∃ i, p.SameCycle x (e i)) (x : V) :
    ∃ i, (p * a.viaEmbedding e).SameCycle x (e i) := by
  obtain ⟨i, hi⟩ := hit x
  obtain ⟨n, hn⟩ := hi.exists_nat_pow_eq
  clear hi
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Perm.one_apply] at hn
    exact ⟨i, hn.sameCycle _⟩
  | succ n ih =>
    by_cases hx : x ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hx
      exact ⟨j, .rfl⟩
    rw [pow_succ, Perm.mul_apply] at hn
    obtain ⟨j, hj⟩ := ih (p x) hn
    rw [← viaEmbedding_apply_of_notMem a e x hx] at hj
    exact ⟨j, sameCycle_apply_left.mp hj⟩

/-- Interchange the factors of a full cycle by `IsCycleOn.conj`. -/
private theorem flip_cycle (f g : Perm S) (h : (f * g).IsCycleOn Set.univ) :
    (g * f).IsCycleOn Set.univ := by
  simpa [mul_assoc, Set.image_univ] using h.conj (g := g)

/-- Apply `isCycleOn_univ_iff_firstReturn` after changing the return permutation
by `hasFirstReturn_mul_viaEmbedding`. -/
private theorem cycle_matching_iff [Finite V] [Finite S] (a : Perm S)
    (hr : HasFirstReturn p e c) (hit : ∀ x, ∃ i, p.SameCycle x (e i)) :
    (p * a.viaEmbedding e).IsCycleOn Set.univ ↔ (a * c).IsCycleOn Set.univ := by
  rw [isCycleOn_univ_iff_firstReturn (hasFirstReturn_mul_viaEmbedding hr)
    (hit_after_matching a hit)]
  exact ⟨flip_cycle c a, flip_cycle a c⟩

/-- If a permutation `p` of a finite set has first return `c` on the finite
set of marks `e` and every orbit meets a mark, choices fixing or advancing by
`w` on the marks give a full cycle exactly when the corresponding choices
extended by the identity off the marks can give a full cycle on all points. -/
public theorem matching_iff_return [Finite V] [Finite S] (w : Perm S)
    (hr : HasFirstReturn p e c) (hit : ∀ x, ∃ i, p.SameCycle x (e i)) :
    (∃ a : Perm V, (∀ i, a i = i ∨ a i = w.viaEmbedding e i) ∧ (a * p).IsCycleOn Set.univ) ↔
    ∃ b : Perm S, (∀ i, b i = i ∨ b i = w i) ∧ (b * c).IsCycleOn Set.univ := by
  constructor
  · rintro ⟨a, ha, hc⟩
    obtain ⟨b, hb, he⟩ := factor_matching (p := 1) (w := w) (e := e) (u := a) ha
    rw [one_mul] at he
    rw [he] at hc
    exact ⟨b, hb, (cycle_matching_iff b hr hit).mp (flip_cycle _ _ hc)⟩
  · rintro ⟨b, hb, hc⟩
    refine ⟨b.viaEmbedding e, fun i => ?_, flip_cycle _ _ ((cycle_matching_iff b hr hit).mpr hc)⟩
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [viaEmbedding_apply, viaEmbedding_apply]
      exact (hb j).imp (congrArg e) (congrArg e)
    · exact .inl (viaEmbedding_apply_of_notMem _ _ _ hi)

/-- Let `p` permute at least three vertices, with a finite set of slots marked by
`e`. Each orbit meets a mark, the first return on marks is `c`, and the first two
successors after each mark are unmarked. Let `w` permute the slots. Allow undirected
edges from each vertex to its successor under either `p` or `p * w.viaEmbedding e`.

A cycle through all vertices using those edges exists if and only if some permutation
`a` of the slots, fixing or advancing each slot by `w`, makes `a * c` a cycle through
all slots. By `matching_on_orbit`, these choices are uniform on each wheel. The
contraction uses `isCycleOn_univ_iff_firstReturn` and `hasFirstReturn_mul_viaEmbedding`. -/
public theorem cycle_iff_matching [Fintype V] [Finite S] (w : Perm S)
    (hn : 3 ≤ Fintype.card V) (hr : HasFirstReturn p e c)
    (hit : ∀ x, ∃ i, p.SameCycle x (e i))
    (hgap : ∀ i, p (e i) ∉ Set.range e ∧ p (p (e i)) ∉ Set.range e) :
    (∃ u : Perm V, u.IsCycleOn Set.univ ∧ ∀ x,
      (u x = p x ∨ u x = p (w.viaEmbedding e x)) ∨
      (x = p (u x) ∨ x = p (w.viaEmbedding e (u x)))) ↔
    ∃ a : Perm S, (∀ i, a i = i ∨ a i = w i) ∧ (a * c).IsCycleOn Set.univ := by
  constructor
  · rintro ⟨u, hc, hstep⟩
    have extract (v : Perm V) (hv : v.IsCycleOn Set.univ)
        (hf : ∀ x, v x = p x ∨ v x = p (w.viaEmbedding e x)) :
        ∃ a : Perm S, (∀ i, a i = i ∨ a i = w i) ∧ (a * c).IsCycleOn Set.univ := by
      obtain ⟨a, ha, rfl⟩ := factor_matching hf
      exact ⟨a, ha, (cycle_matching_iff a hr hit).mp hv⟩
    by_cases hf : ∃ x, u x = p x ∨ u x = p (w.viaEmbedding e x)
    · obtain ⟨x, hx⟩ := hf
      exact extract u hc (forward_of_step hn hgap hc hstep x hx)
    · refine extract u⁻¹ hc.inv fun x => ?_
      have he := (hstep (u.symm x)).resolve_left (fun h => hf ⟨_, h⟩)
      rw [u.apply_symm_apply] at he
      exact he
  · rintro ⟨a, ha, hc⟩
    refine ⟨p * a.viaEmbedding e, (cycle_matching_iff a hr hit).mpr hc, fun x => .inl ?_⟩
    rw [Perm.mul_apply]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx
      rw [viaEmbedding_apply, viaEmbedding_apply]
      exact (ha i).imp (congrArg (fun j => p (e j))) (congrArg (fun j => p (e j)))
    · exact .inl (congrArg p (viaEmbedding_apply_of_notMem _ _ _ hx))

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
