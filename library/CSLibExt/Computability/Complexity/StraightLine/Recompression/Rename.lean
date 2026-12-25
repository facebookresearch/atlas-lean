/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Renaming the letters of a grammar
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Phases

/-!
# Renaming the letters of a grammar

`letterList G` lists the letters of the letter symbols of `G`, rule by rule. `rename G` replaces
every letter by the position of its first occurrence in that list. It renames the strings of all
rules letter by letter, injectively on the letters that occur, and makes every letter smaller than
the length of the list.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

/-- **The letters of a grammar**, rule by rule and symbol by symbol. -/
def letterList (G : Grammar) : List ℕ :=
  G.flatMap fun b => b.filterMap fun s => if s.2 = 0 then none else some s.1

/-- Renaming a letter symbol by the position of the first occurrence of its letter in `L`. -/
def renameSym (L : List ℕ) (s : Sym) : Sym := if s.2 = 0 then s else (L.idxOf s.1, s.2)

/-- **Renaming the letters of a grammar** by their positions in `L`. -/
def renameWith (L : List ℕ) (G : Grammar) : Grammar := G.map (·.map (renameSym L))

/-- **Renaming the letters of a grammar** by the positions of their first occurrences. -/
def rename (G : Grammar) : Grammar := renameWith (letterList G) G

private theorem evals_renameWith (L : List ℕ) (G : Grammar) :
    evals (renameWith L G) = (evals G).map (·.map L.idxOf) := by
  induction G using List.reverseRecOn with
  | nil => rfl
  | append_singleton G b ih =>
    have e : renameWith L (G ++ [b]) = renameWith L G ++ [b.map (renameSym L)] := by
      simp [renameWith]
    rw [e, evals_snoc, evals_snoc, ih, List.map_append]
    congr 2
    simp only [bodyEval, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun s _ => ?_
    by_cases h0 : s.2 = 0
    · simp only [renameSym, h0, ↓reduceIte, symEval, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      cases (evals G)[s.1]? <;> rfl
    · simp [renameSym, symEval, h0, List.map_replicate]

private theorem eval_renameWith (L : List ℕ) (G : Grammar) (k : ℕ) :
    eval (renameWith L G) k = (eval G k).map L.idxOf := by
  rw [eval, eval, evals_renameWith, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases (evals G)[k]? <;> rfl

/-- The letters of the strings of a grammar are letters of its letter symbols. -/
theorem mem_letterList {G : Grammar} {k a : ℕ} (h : a ∈ eval G k) : a ∈ letterList G := by
  induction G using List.reverseRecOn generalizing k with
  | nil => simp [eval, evals, ruleRec] at h
  | append_singleton G b ih =>
    have hL : letterList (G ++ [b]) = letterList G ++
        b.filterMap (fun s => if s.2 = 0 then none else some s.1) := by
      simp [letterList]
    rw [hL]
    by_cases hk : k < G.length
    · rw [eval_append_left _ _ hk] at h
      exact List.mem_append_left _ (ih h)
    by_cases hk' : k = G.length
    · subst hk'
      rw [eval_snoc_self, bodyEval] at h
      obtain ⟨s, hs, has⟩ := List.mem_flatMap.mp h
      by_cases h0 : s.2 = 0
      · simp only [symEval, h0, ↓reduceIte] at has
        rw [getD_evals] at has
        exact List.mem_append_left _ (ih has)
      · simp only [symEval, h0, ↓reduceIte, List.mem_replicate] at has
        refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨s, hs, ?_⟩)
        simp [h0, has.2]
    · rw [eval_of_length_le (by simp; omega)] at h
      simp at h

/-- **Renaming renames the string of every rule**, letter by letter. -/
theorem eval_rename (G : Grammar) (k : ℕ) :
    eval (rename G) k = (eval G k).map (letterList G).idxOf :=
  eval_renameWith _ G k

/-- **Renaming keeps equality of strings.** Two rules describe the same string after renaming
exactly when they do so before. -/
theorem eval_rename_inj {G : Grammar} {i j : ℕ} :
    eval (rename G) i = eval (rename G) j ↔ eval G i = eval G j := by
  rw [eval_rename, eval_rename]
  constructor
  · intro h
    have hlen : (eval G i).length = (eval G j).length := by
      simpa using congrArg List.length h
    apply List.ext_getElem hlen
    intro n h₁ h₂
    have e : (letterList G).idxOf (eval G i)[n] = (letterList G).idxOf (eval G j)[n] := by
      have := congrArg (fun l => l[n]?) h
      simpa [List.getElem?_map, h₁, h₂] using this
    exact (List.idxOf_inj (mem_letterList (List.getElem_mem h₁))).mp e
  · intro h; rw [h]

/-- **Renamed letters are small**: after renaming, the letters of the strings of all rules are below
the number of letters that `letterList` lists. -/
theorem lt_of_mem_eval_rename {G : Grammar} {k a : ℕ} (h : a ∈ eval (rename G) k) :
    a < (letterList G).length := by
  rw [eval_rename] at h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  exact List.idxOf_lt_length_iff.mpr (mem_letterList hb)

/-- Renaming keeps the number of letter symbols. -/
theorem length_letterList_rename (G : Grammar) :
    (letterList (rename G)).length = (letterList G).length := by
  have h : ∀ (L : List ℕ) (b : List Sym),
      ((b.map (renameSym L)).filterMap fun s => if s.2 = 0 then none else some s.1).length =
        (b.filterMap fun s => if s.2 = 0 then none else some s.1).length := by
    intro L b
    rw [List.filterMap_map]
    induction b with
    | nil => rfl
    | cons s b ih => by_cases h : s.2 = 0 <;> simp [renameSym, h, ih]
  simp only [letterList, rename, renameWith, List.length_flatMap, List.map_map]
  congr 1
  exact List.map_congr_left fun b _ => h _ b

theorem length_rename (G : Grammar) : (rename G).length = G.length := List.length_map _

theorem refs_rename {G : Grammar} {k : ℕ} {s : Sym} (hs : s ∈ (rename G).getD k [])
    (h0 : s.2 = 0) : s ∈ G.getD k [] := by
  simp only [rename, renameWith, List.getD_eq_getElem?_getD, List.getElem?_map] at hs ⊢
  rcases hb : G[k]? with _ | b <;> rw [hb] at hs
  · simp at hs
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    by_cases h : t.2 = 0
    · simpa [renameSym, h] using ht
    · simp [renameSym, h] at h0

theorem singleLetters_rename {G : Grammar} (hG : SingleLetters G) : SingleLetters (rename G) := by
  intro b hb s hs
  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  have := hG b' hb' t ht
  unfold renameSym
  split_ifs <;> exact this

end Cslib.Complexity.StraightLine.Recompression
