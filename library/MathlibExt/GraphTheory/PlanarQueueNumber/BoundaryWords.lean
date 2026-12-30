/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.ChildBoundary

/-! # Vertical subpaths and bounded concatenations along face boundaries -/

namespace PlanarQueueNumber

open SimpleGraph

/-- **Vertical boundary piece.** A boundary piece is a contiguous subword of an upward path, read
in either direction. The empty piece can be discarded when splitting a boundary. -/
@[expose] public def VerticalWord {V : Type*} {G : SimpleGraph V} {r : V} (T : BFSParents G r)
    (l : List V) : Prop :=
  l = [] ∨ ∃ a b, ∃ p : G.Walk a b, T.Up p ∧ (l <:+: p.support ∨ l.reverse <:+: p.support)

-- Contiguous subwords of a vertical piece are vertical.
public theorem VerticalWord.infix {V : Type*} {G : SimpleGraph V} {r : V} {T : BFSParents G r}
    {xs ys : List V}
    (h : VerticalWord T ys) (sub : xs <:+: ys) : VerticalWord T xs := by
  rcases h with rfl | ⟨a,b,p,hp,h|h⟩
  · exact Or.inl (by simpa using sub)
  · exact Or.inr ⟨a,b,p,hp,Or.inl (sub.trans h)⟩
  · exact Or.inr ⟨a,b,p,hp,Or.inr (sub.reverse.trans h)⟩

-- Reversal does not change verticality.
public theorem VerticalWord.reverse {V : Type*} {G : SimpleGraph V} {r : V} {T : BFSParents G r}
    {xs : List V}
    (h : VerticalWord T xs) : VerticalWord T xs.reverse := by
  rcases h with rfl | ⟨a,b,p,hp,h|h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a,b,p,hp,Or.inr (by simpa using h)⟩
  · exact Or.inr ⟨a,b,p,hp,Or.inl h⟩

/-- **Packing a boundary word.** The word is a concatenation of at most $n$ nonempty consecutive
pieces satisfying the prescribed condition. -/
@[expose] public def Packed {V : Type*} (ok : List V → Prop) (n : ℕ) (w : List V) : Prop :=
  ∃ P : List (List V), P.flatten = w ∧ P.length ≤ n ∧ ∀ p ∈ P, p ≠ [] ∧ ok p

-- The empty word needs no pieces.
public theorem Packed.nil {V : Type*} {ok : List V → Prop} {n : ℕ} : Packed ok n [] := ⟨[],by simp⟩

-- One allowed piece suffices for its own word, including when it is empty.
public theorem Packed.one {V : Type*} {ok : List V → Prop} {w : List V} (h : ok w) : Packed ok 1
    w := by
  by_cases hn : w = []
  · exact hn ▸ Packed.nil
  · exact ⟨[w],by simp [hn,h]⟩

-- Raising the piece budget preserves a packing.
public theorem Packed.mono {V : Type*} {ok : List V → Prop} {n m : ℕ} {w : List V}
    (h : Packed ok n w) (hm : n ≤ m) : Packed ok m w := by
  obtain ⟨p,hp,hl,ho⟩ := h; exact ⟨p,hp,hl.trans hm,ho⟩

/-- **Concatenating packings.** Concatenation adds the piece budgets. -/
public theorem Packed.append {V : Type*} {ok : List V → Prop} {n m : ℕ} {u v : List V}
    (hu : Packed ok n u) (hv : Packed ok m v) : Packed ok (n+m) (u++v) := by
  obtain ⟨p,rfl,hp,ho⟩ := hu
  obtain ⟨q,rfl,hq,ho'⟩ := hv
  exact ⟨p++q,List.flatten_append,by simp; omega,fun a ha => (List.mem_append.mp ha).elim (ho a)
    (ho' a)⟩

-- If taking a prefix preserves single pieces, a prefix of a packed word needs no more pieces.
public theorem Packed.take {V : Type*} {ok : List V → Prop} {n : ℕ} {w : List V} (h : Packed ok n w)
    (cut : ∀ p i, ok p → ok (p.take i)) (i : ℕ) : Packed ok n (w.take i) := by
  obtain ⟨P,rfl,hlen,ho⟩ := h
  suffices haux : ∀ P : List (List V), (∀ p ∈ P, p ≠ [] ∧ ok p) → ∀ i, Packed ok P.length
    (P.flatten.take i) from
    (haux P ho i).mono hlen
  intro ps
  induction ps with
  | nil => simp [Packed.nil]
  | cons p ps ih =>
    intro h i
    obtain ⟨hp,hgood⟩ := h p List.mem_cons_self
    simp only [List.flatten_cons,List.take_append,List.length_cons]
    by_cases hl : i ≤ p.length
    · rw [Nat.sub_eq_zero_of_le hl,List.take_zero,List.append_nil]
      exact (Packed.one (cut p i hgood)).mono (by omega)
    · rw [List.take_of_length_le (by omega)]
      simpa only [Nat.add_comm 1] using (Packed.one hgood).append (ih (fun x hx => h x
        (List.mem_cons_of_mem _ hx)) (i-p.length))

-- If taking a suffix preserves single pieces, a suffix of a packed word needs no more pieces.
public theorem Packed.drop {V : Type*} {ok : List V → Prop} {n : ℕ} {w : List V} (h : Packed ok n w)
    (cut : ∀ p i, ok p → ok (p.drop i)) (i : ℕ) : Packed ok n (w.drop i) := by
  obtain ⟨P,rfl,hlen,ho⟩ := h
  suffices haux : ∀ P : List (List V), (∀ p ∈ P, p ≠ [] ∧ ok p) → ∀ i, Packed ok P.length
    (P.flatten.drop i) from
    (haux P ho i).mono hlen
  intro ps
  induction ps with
  | nil => simp [Packed.nil]
  | cons p ps ih =>
    intro h i
    obtain ⟨hp,hgood⟩ := h p List.mem_cons_self
    simp only [List.flatten_cons,List.drop_append,List.length_cons]
    by_cases hl : i ≤ p.length
    · rw [Nat.sub_eq_zero_of_le hl,List.drop_zero]
      have hr : Packed ok ps.length ps.flatten := ⟨ps,rfl,le_rfl,fun x hx => h x
        (List.mem_cons_of_mem _ hx)⟩
      exact ((Packed.one (cut p i hgood)).append hr).mono (by omega)
    · rw [List.drop_of_length_le (by omega),List.nil_append]
      exact (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _).mono (by omega)

end PlanarQueueNumber
