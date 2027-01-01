/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Replacing paths between shared vertices

When several copies of a graph share a set of vertices, projecting a cycle may repeat
ordinary vertices. For each ordered pair of shared vertices and each possible interior
size, mark a small transversal if one exists. A segment missing the marks can then be
replaced even after the rest of the cycle has been rebuilt. We allow equal endpoints
so a cycle meeting just one shared vertex needs no separate replacement argument.
-/

@[expose] public section

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.PowerCycle

universe u
variable {V A : Type u} {G : SimpleGraph V} {H : SimpleGraph A} {B n : ℕ}
  {J E : Finset V} {f : A → V}

/-- The list `l` records all intermediate vertices, with repetitions allowed. -/
def Route (G : SimpleGraph V) (x : V) (l : List V) (y : V) : Prop :=
  (x :: (l ++ [y])).IsChain G.Adj

/-- A closed route with `n` steps and no repetitions except the closing vertex.
The length condition excluding one- and two-step routes is imposed separately. -/
def Circuit (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ a l, Route G a l a ∧ (a :: l).Nodup ∧ l.length + 1 = n

/-- Cutting a route at a specified interior vertex, by `List.isChain_split`. -/
theorem route_split {x y z : V} {l r : List V} :
    Route G x (l ++ y :: r) z ↔ Route G x l y ∧ Route G y r z := by
  unfold Route
  simpa only [List.cons_append, List.append_assoc] using
    (List.isChain_split (R := G.Adj) (l₁ := x :: l) (c := y) (l₂ := r ++ [z]))

/-- Adjacency-preserving maps send routes to routes on their image lists, by
`List.isChain_map_of_isChain`. -/
theorem Route.map {x y : A} {l : List A} (h : Route H x l y)
    (hf : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) : Route G (f x) (l.map f) (f y) := by
  simpa [Route] using List.isChain_map_of_isChain f hf h

/-- `Safe G J E B` requires any adjacency-preserving map to `G` missing `E` to transfer
circuits of length at most `B` to `G` if its fibers over `J` have size at most one and
it is injective along every simple chain whose image avoids `J`. -/
def Safe (G : SimpleGraph V) (J E : Finset V) (B : ℕ) : Prop :=
  ∀ {A : Type u} {H : SimpleGraph A} (f : A → V),
    (∀ a b, H.Adj a b → G.Adj (f a) (f b)) → (∀ a, f a ∉ E) →
    (∀ a b, f a ∈ J → f a = f b → a = b) →
    (∀ l : List A, l.IsChain H.Adj → l.Nodup → (∀ a ∈ l, f a ∉ J) → (l.map f).Nodup) →
    ∀ n ≤ B, Circuit H n → Circuit G n

private def Spare (G : SimpleGraph V) (J E : Finset V) (B : ℕ) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, ∀ l : List V, l.length < B → Route G x l y → l.Nodup →
    (∀ v ∈ l, v ∉ J) → (∀ v ∈ l, v ∉ E) →
    ∀ F : Finset V, F.card ≤ B → ∃ k : List V, k.length = l.length ∧ Route G x k y ∧
      k.Nodup ∧ (∀ v ∈ k, v ∉ J) ∧ ∀ v ∈ k, v ∉ F

private theorem mark (G : SimpleGraph V) (J : Finset V) (B : ℕ) :
    ∃ E : Finset V, Disjoint E J ∧ E.card ≤ J.card ^ 2 * B ^ 2 ∧ Spare G J E B := by
  classical
  let Occ (s : V × V × ℕ) (l : List V) :=
    l.length = s.2.2 ∧ Route G s.1 l s.2.1 ∧ l.Nodup ∧ ∀ v ∈ l, v ∉ J
  -- Keep one small transversal when possible. Otherwise each forbidden set of the
  -- permitted size can be avoided by some representative of the signature.
  have one (s : V × V × ℕ) : ∃ D : Finset V, D.card ≤ B ∧ Disjoint D J ∧
      ((∀ l, Occ s l → ∃ v ∈ l, v ∈ D) ∨
        ∀ F : Finset V, F.card ≤ B → ∃ l, Occ s l ∧ ∀ v ∈ l, v ∉ F) := by
    by_cases h : ∀ F : Finset V, F.card ≤ B → ∃ l, Occ s l ∧ ∀ v ∈ l, v ∉ F
    · exact ⟨∅, by simp, by simp, Or.inr h⟩
    push Not at h
    obtain ⟨F, hF, h⟩ := h
    refine ⟨F \ J, (card_le_card sdiff_subset).trans hF,
      disjoint_left.mpr (fun _ hv => (mem_sdiff.mp hv).2), Or.inl ?_⟩
    intro l hl
    obtain ⟨v, hv, hvF⟩ := h l hl
    exact ⟨v, hv, mem_sdiff.mpr ⟨hvF, hl.2.2.2 _ hv⟩⟩
  choose D hb hd ht using one
  let S := J ×ˢ (J ×ˢ range B)
  refine ⟨S.biUnion D, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro v hv hvJ
    obtain ⟨s, _, hs⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (hd s) hs hvJ
  · refine card_biUnion_le.trans ((sum_le_card_nsmul S _ B (fun i _ => hb i)).trans ?_)
    simp only [S, card_product, card_range, smul_eq_mul]
    exact le_of_eq (by ring)
  · intro x hx y hy l hl hc hn hj he F hF
    have hs : (x, y, l.length) ∈ S := by simp [S, hx, hy, hl]
    rcases ht (x, y, l.length) with h | h
    · obtain ⟨v, hv, hvD⟩ := h l ⟨rfl, hc, hn, hj⟩
      exact (he v hv (mem_biUnion.mpr ⟨_, hs, hvD⟩)).elim
    · obtain ⟨k, ⟨hk, hr, hn', hj'⟩, ha⟩ := h F hF
      exact ⟨k, hk, hr, hn', hj', ha⟩

-- Split at the first match using `List.find?_eq_some_iff_append`.
private theorem cut (P : A → Prop) (l : List A) (h : ∃ a ∈ l, P a) :
    ∃ s a t, l = s ++ a :: t ∧ P a ∧ ∀ b ∈ s, ¬P b := by
  classical
  have hs : (l.find? (fun x => decide (P x))).isSome := by simpa using h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hp, s, t, e, hst⟩ := List.find?_eq_some_iff_append.mp ha
  exact ⟨s, a, t, e, by simpa using hp, by simpa using hst⟩

private theorem replaceBetween (hs : Spare G J E B)
    (hf : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) (he : ∀ a, f a ∉ E)
    (hi : ∀ a b, f a ∈ J → f a = f b → a = b)
    (ho : ∀ l : List A, l.IsChain H.Adj → l.Nodup → (∀ a ∈ l, f a ∉ J) → (l.map f).Nodup)
    {x y : A} (hx : f x ∈ J) (l : List A) (hl : l.length < B)
    (hc : Route H x l y) (hd : l.Nodup) :
    ∃ k : List V, k.length = l.length ∧ Route G (f x) k (f y) ∧ k.Nodup ∧
      ∀ v ∈ k, v ∈ J → v ∈ l.map f := by
  classical
  induction l using WellFounded.induction (measure (@List.length A)).wf generalizing x with
  | h l ih =>
    by_cases hit : ∃ a ∈ l, f a ∈ J
    · obtain ⟨s, a, t, rfl, ha, haway⟩ := cut (fun a => f a ∈ J) l hit
      obtain ⟨hp, hq⟩ := route_split.mp hc
      obtain ⟨ds, dt, _⟩ := List.nodup_append.mp hd
      obtain ⟨hat, dt⟩ := List.nodup_cons.mp dt
      simp only [List.length_append, List.length_cons] at hl
      have ht : t.length < (s ++ a :: t).length := by simp; omega
      obtain ⟨r, hr, hqr, dr, jr⟩ := ih t ht ha (by omega) hq dt
      have hsc : s.IsChain H.Adj := (show (s ++ [a]).IsChain H.Adj from hp.tail).left_of_append
      have hm := ho s hsc ds haway
      have j : ∀ v ∈ s.map f, v ∉ J := by simpa using haway
      have e : ∀ v ∈ s.map f, v ∉ E := by simp [he]
      have b : r.toFinset.card ≤ B := r.toFinset_card_le.trans (by omega)
      obtain ⟨p, hlen, hpp, dp, jp, ap⟩ := hs _ hx _ ha (s.map f) (by simp; omega)
        (hp.map hf) hm j e r.toFinset b
      have notin : f a ∉ r := by
        intro h
        obtain ⟨v, hv, hv'⟩ := List.mem_map.mp (jr _ h ha)
        exact hat ((hi a v ha hv'.symm).symm ▸ hv)
      refine ⟨p ++ f a :: r, by simp [hlen, hr], route_split.mpr ⟨hpp, hqr⟩,
        List.nodup_append.mpr ⟨dp, List.nodup_cons.mpr ⟨notin, dr⟩, ?_⟩, ?_⟩
      · rintro v hv w hw rfl
        rcases List.mem_cons.mp hw with eq | h
        · exact jp _ hv (eq.symm ▸ ha)
        · exact ap _ hv (List.mem_toFinset.mpr h)
      · intro v hv vj
        rcases List.mem_append.mp hv with h | h
        · exact (jp _ h vj).elim
        rcases List.mem_cons.mp h with rfl | h
        · simp
        · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
          exact .inr (.inr (jr v h vj))
    · push Not at hit
      have hcl : l.IsChain H.Adj := (show (l ++ [y]).IsChain H.Adj from hc.tail).left_of_append
      exact ⟨l.map f, List.length_map f, hc.map hf, ho l hcl hd hit, fun _ h _ => h⟩

private theorem rotate {a b : A} {l r : List A} (hc : Route H a (l ++ b :: r) a)
    (hd : (a :: (l ++ b :: r)).Nodup) :
    Route H b (r ++ a :: l) b ∧ (b :: (r ++ a :: l)).Nodup := by
  exact ⟨route_split.mpr (route_split.mp hc).symm,
    (List.nodup_append_comm (l₁ := a :: l) (l₂ := b :: r)).mp hd⟩

private theorem safe_of_spare (hs : Spare G J E B) : Safe G J E B := by
  intro A H f hf he hi ho n hn c
  have based (a : A) (l : List A) (ha : f a ∈ J) (hc : Route H a l a)
      (hd : (a :: l).Nodup) (hl : l.length + 1 = n) : Circuit G n := by
    obtain ⟨hal, dl⟩ := List.nodup_cons.mp hd
    obtain ⟨k, hk, hck, dk, hj⟩ := replaceBetween hs hf he hi ho ha l (by omega) hc dl
    refine ⟨f a, k, hck, List.nodup_cons.mpr ⟨?_, dk⟩, by omega⟩
    intro h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp (hj _ h ha)
    exact hal ((hi a b ha eq.symm).symm ▸ hb)
  obtain ⟨a, l, hc, hd, hl⟩ := c
  by_cases ha : f a ∈ J
  · exact based a l ha hc hd hl
  by_cases hit : ∃ b ∈ l, f b ∈ J
  · obtain ⟨b, hb, hj⟩ := hit
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hb
    obtain ⟨hr, dr⟩ := rotate hc hd
    exact based b _ hj hr dr (by simp at hl ⊢; omega)
  · push Not at hit
    have h : (a :: l).IsChain H.Adj :=
      List.IsChain.left_of_append (l₂ := [a]) hc
    exact ⟨f a, l.map f, hc.map hf, ho _ h hd (by simpa [ha] using hit), by simp [hl]⟩

/-- Given a pool `J` of shared vertices and a length bound `B`, at most `|J|² B²`
marks outside `J` suffice for every projection satisfying the conditions of `Safe`. -/
theorem exists_safe (G : SimpleGraph V) (J : Finset V) (B : ℕ) :
    ∃ E : Finset V, Disjoint E J ∧ E.card ≤ J.card ^ 2 * B ^ 2 ∧ Safe G J E B := by
  obtain ⟨E, hd, hb, hs⟩ := mark G J B
  exact ⟨E, hd, hb, safe_of_spare hs⟩

end MathlibExt.GraphTheory.PowerCycle
