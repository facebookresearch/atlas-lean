/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ReplaceAll
import Mathlib.Data.Nat.Find

/-!
# Leftmost-longest replaceAll

At each position, search for the longest accepted prefix. Copy one letter if no prefix
matches. For a nullable pattern, replace even an empty prefix and copy the next letter, if
there is one, before resuming the scan. Only a decidable equality on the alphabet is needed
for the scan; the specification packages it for an arbitrary finite alphabet.
-/

public section

namespace Cslib.ReplaceAllWanted

open Cslib.Language.ReplaceAll

private def longest {α : Type*} [DecidableEq α] (e : RegularExpression α) (u : List α) : ℕ :=
  Nat.findGreatest (fun k => u.take k ∈ e.matches') u.length

private theorem longest_eq {α : Type*} [DecidableEq α] (e : RegularExpression α) (p t : List α)
    (hm : p ∈ e.matches') (hmax : ∀ q : List α, q <+: t → q ≠ [] → p ++ q ∉ e.matches') :
    longest e (p ++ t) = p.length := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by simp, fun _ => by simpa only [List.take_append_length] using hm, ?_⟩
  intro n hn hbound hmatch
  have hpos : 0 < (t.take (n - p.length)).length := by
    simp only [List.length_append] at hbound
    simp only [List.length_take]
    omega
  apply hmax (t.take (n - p.length)) (List.take_prefix _ _) (by rintro h; simp [h] at hpos)
  simpa only [List.take_append, List.take_of_length_le hn.le] using hmatch

private def scan {α : Type*} [DecidableEq α] (e : RegularExpression α) (v u : List α) : List α :=
  let k := longest e u
  if [] ∈ e.matches' then
    if ht : k < u.length then
      have : ((u.drop k).drop 1).length < u.length := by simp only [List.length_drop]; omega
      v ++ (u.drop k).take 1 ++ scan e v ((u.drop k).drop 1)
    else v
  else if hz : k = 0 then
    match u with
    | [] => []
    | a :: t => a :: scan e v t
  else
    have hle : k ≤ u.length := Nat.findGreatest_le _
    have : (u.drop k).length < u.length := by simp only [List.length_drop]; omega
    v ++ scan e v (u.drop k)
termination_by u.length

private theorem scan_skip {α : Type*} [DecidableEq α] (e : RegularExpression α)
    (v t : List α) (a : α) (h : a :: t ∉ e.matches' * (⊤ : Language α)) :
    scan e v (a :: t) = a :: scan e v t := by
  have hn : [] ∉ e.matches' := fun he => h (Language.mem_mul.2 ⟨[], he, a :: t, trivial, rfl⟩)
  have hk : longest e (a :: t) = 0 := Nat.findGreatest_eq_zero_iff.2 fun {n} _ _ hm =>
    h (Language.mem_mul.2 ⟨_, hm, _, trivial, List.take_append_drop n (a :: t)⟩)
  rw [scan.eq_def]
  simp [hn, hk]

private theorem copy_prefix {α : Type*} [DecidableEq α] (e : RegularExpression α) (v p w : List α)
    (h : ∀ q : List α, q <+: p → q ≠ p → (p ++ w).drop q.length ∉ e.matches' * (⊤ : Language α)) :
    scan e v (p ++ w) = p ++ scan e v w := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hs := h [] List.nil_prefix (by simp)
    change scan e v (a :: (p ++ w)) = a :: (p ++ scan e v w)
    rw [scan_skip e v _ a (by simpa using hs)]
    congr 1
    apply ih
    intro q hq hne
    simpa using h (a :: q) ((List.cons_prefix_cons).2 ⟨rfl, hq⟩) (by simpa using hne)

private theorem scan_spec {α : Type*} [Finite α] [DecidableEq α] :
    ReplaceAllSpec (fun (u : List α) e v => scan e v u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v e h
    have hn : [] ∉ e.matches' := fun he => h ⟨u, [], [], by simp, he⟩
    have hend : scan e v [] = [] := by rw [scan.eq_def]; simp [hn, longest]
    have hcopy := copy_prefix e v u [] (by
      intro q hq _ hstart
      obtain ⟨m, hm, t, _, hmt⟩ := Language.mem_mul.1 hstart
      apply h ⟨q, m, t, ?_, hm⟩
      simpa only [List.append_nil, List.append_assoc] using
        (List.prefix_iff_eq_append.mp hq).symm.trans (congrArg (q ++ ·) (by simpa using hmt.symm)))
    simpa [hend] using hcopy
  · rintro u v e he ⟨_, h | h⟩
    · exact (h.1 he).elim
    · have hk : longest e u = u.length := Nat.findGreatest_eq (by simpa using h.2.1)
      change scan e v u = v
      rw [scan.eq_def]
      simp [he, hk]
  · rintro u p t v a e he _ ⟨rfl, h | h⟩
    · exact (h.1 he).elim
    · have hk := longest_eq e p (a :: t) h.2.1 h.2.2.2
      change scan e v (p ++ a :: t) = v ++ [a] ++ scan e v t
      rw [scan.eq_def]
      simp [he, hk]
  · rintro u p m t v e hn ⟨rfl, h | h⟩
    · obtain ⟨_, hm, hleft, hmax⟩ := h
      have hpos : m.length ≠ 0 := fun hz => hn (List.eq_nil_of_length_eq_zero hz ▸ hm)
      change scan e v (p ++ m ++ t) = p ++ v ++ scan e v t
      rw [List.append_assoc, copy_prefix e v p (m ++ t) (by simpa [List.append_assoc] using hleft),
        List.append_assoc]
      apply congrArg (p ++ ·)
      rw [scan.eq_def]
      simp [hn, longest_eq e m t hm hmax, hpos]
    · exact (hn h.1).elim

/-- **Leftmost-longest replaceAll.** The wanted target: a function `f` taking the subject,
the pattern and the replacement, together with a proof that `f` satisfies `ReplaceAllSpec`.
This declaration supplies neither. Any solution must satisfy the four equations:
`f u e v = u` if `u` has no factor in `L(e)`; `f u e v = v` if `ε ∈ L(e)` and `u` itself is
the leftmost and longest matching of `e` in `u`; `f u e v = v ++ [a] ++ f u₂ e v` if
`ε ∈ L(e)` with `u = u₁ ++ [a] ++ u₂` and `u₁` the leftmost and longest matching of `e` in
`u`; and `f u e v = u₁ ++ v ++ f u₃ e v` if `ε ∉ L(e)` with `u = u₁ ++ u₂ ++ u₃` and `u₂` the
leftmost and longest matching of `e` in `u`. Any solution must therefore give the page's
values, for example `f abab ab d = dd`, `f baac a+ b = bbc`, `f aaaa ε d = dadadadad` and
`f baac a* b = bbbcb`.

Source: T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string
constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2
(POPL), Article 3, 2018, doi:10.1145/3158091; full version arXiv:1711.03363v1,
https://arxiv.org/abs/1711.03363v1: Definition 2.1, Section 3.1, Definition 3.1,
Example 3.2, Definition 3.3 and Example 3.4. -/
noncomputable def replaceAll {α : Type*} [Finite α] :
    { f : List α → RegularExpression α → List α → List α // ReplaceAllSpec f } :=
  letI := Classical.decEq α
  ⟨fun u e v => scan e v u, scan_spec⟩

end Cslib.ReplaceAllWanted
