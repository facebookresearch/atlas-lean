/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.WeakMemory.RC11

/-!
# RC11 coherence and the C11 coherence axioms

We use the relations of an RC11 execution. Composition `R ;; S` follows `R` first.
-/

public section

namespace Cslib.Semantics.WeakMemory.RC11.Execution

open Relation

local infixr:75 " ;; " => Relation.Comp

variable {L V : Type*}

private theorem not_write_of_read {l : Label L V} (hr : l.isRead) (hw : l.isWrite) : False := by
  cases l <;> simp [Label.isRead, Label.isWrite] at hr hw

variable [Finite L] [Finite V] {zero : V} {n : ℕ} (G : Execution L V zero n)

/-- In any RC11 execution, an extended coherence edge is exactly a reads-from edge,
a modification-order edge or a reads-before edge, with either of the last two optionally
followed by a reads-from edge. This characterization is derived here. -/
theorem eco_iff (a b : Fin n) : G.eco a b ↔
    G.rf a b ∨ G.mo a b ∨ (G.mo ;; G.rf) a b ∨ G.rb a b ∨ (G.rb ;; G.rf) a b := by
  constructor
  · intro h
    induction h with
    | single e =>
      rcases e with (r | m) | t
      · exact .inl r
      · exact .inr (.inl m)
      · exact .inr (.inr (.inr (.inl t)))
    | @tail b c _ e ih =>
      -- A read can only lead to a write later than its own source.
      have afterRead {w} (r : G.rf w b) : G.mo w c := by
        have hr := (G.rf_spec _ _ r).2.1
        rcases e with (f | m) | ⟨i, t, m⟩
        · exact (not_write_of_read hr (G.rf_spec _ _ f).1).elim
        · exact (not_write_of_read hr (G.mo_spec _ _ m).1).elim
        · exact G.rf_unique _ _ _ t r ▸ m
      have afterWrite {w} (m : G.mo w b) : G.rf b c ∨ G.mo b c := by
        rcases e with edge | ⟨i, r, _⟩
        · exact edge
        · exact (not_write_of_read (G.rf_spec _ _ r).2.1 (G.mo_spec _ _ m).2.1).elim
      rcases ih with r | m | ⟨i, m, r⟩ | ⟨i, r, m⟩ | ⟨i, ⟨j, r, m⟩, f⟩
      · exact .inr (.inl (afterRead r))
      · rcases afterWrite m with f | s
        · exact .inr (.inr (.inl ⟨b, m, f⟩))
        · exact .inr (.inl (G.mo_trans _ _ _ m s))
      · exact .inr (.inl (G.mo_trans _ _ _ m (afterRead r)))
      · rcases afterWrite m with f | s
        · exact .inr (.inr (.inr (.inr ⟨b, ⟨i, r, m⟩, f⟩)))
        · exact .inr (.inr (.inr (.inl ⟨i, r, G.mo_trans _ _ _ m s⟩)))
      · exact .inr (.inr (.inr (.inl ⟨j, r, G.mo_trans _ _ _ m (afterRead f)⟩)))
  · rintro (r | m | ⟨i, m, r⟩ | t | ⟨i, t, r⟩)
    · exact .single (.inl (.inl r))
    · exact .single (.inl (.inr m))
    · exact .tail (.single (.inl (.inr m))) (.inl (.inl r))
    · exact .single (.inr t)
    · exact .tail (.single (.inr t)) (.inl (.inl r))

/-- For any RC11 execution, the coherence field of `Consistent` is equivalent to the
six C11 irreflexivity conditions IRREFLEXIVE-HB, NO-FUTURE-READ, COHERENCE-RW,
COHERENCE-WW, COHERENCE-WR and COHERENCE-RR. Here `Function.swap G.rf` is the converse
of reads-from. The equivalence requires neither completeness nor consistency.

Source: O. Lahav, V. Vafeiadis, J. Kang, C.-K. Hur and D. Dreyer, "Repairing sequential
consistency in C/C++11", *Proceedings of the 38th ACM SIGPLAN Conference on Programming
Language Design and Implementation (PLDI 2017)*, 2017, <https://plv.mpi-sws.org/scfix/paper.pdf>,
Section 3.2 (consistency) and Section 3.4 ("Comparison with C11"), Proposition 1 (the
constraints IRREFLEXIVE-HB, NO-FUTURE-READ, COHERENCE-RW, COHERENCE-WW, COHERENCE-WR and
COHERENCE-RR of C11) (not read; unverified) -/
theorem coherence_iff : Std.Irrefl (G.hb ;; ReflGen G.eco) ↔
    Std.Irrefl G.hb ∧
    Std.Irrefl (G.rf ;; G.hb) ∧
    Std.Irrefl (G.mo ;; G.rf ;; G.hb) ∧
    Std.Irrefl (G.mo ;; G.hb) ∧
    Std.Irrefl (G.mo ;; G.hb ;; Function.swap G.rf) ∧
    Std.Irrefl (G.mo ;; G.rf ;; G.hb ;; Function.swap G.rf) := by
  constructor
  · intro h
    have noReturn {a b} (hb : G.hb a b) (e : G.eco b a) : False :=
      h.irrefl a ⟨b, hb, .single e⟩
    refine ⟨⟨fun a hb => h.irrefl a ⟨a, hb, .refl⟩⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · rintro a ⟨b, r, hb⟩
      exact noReturn hb ((G.eco_iff _ _).mpr (.inl r))
    · rintro a ⟨b, m, c, r, hb⟩
      exact noReturn hb ((G.eco_iff _ _).mpr (.inr (.inr (.inl ⟨b, m, r⟩))))
    · rintro a ⟨b, m, hb⟩
      exact noReturn hb ((G.eco_iff _ _).mpr (.inr (.inl m)))
    · rintro a ⟨b, m, c, hb, r⟩
      exact noReturn hb ((G.eco_iff _ _).mpr (.inr (.inr (.inr (.inl ⟨a, r, m⟩)))))
    · rintro a ⟨b, m, c, f, d, hb, r⟩
      apply noReturn hb
      exact (G.eco_iff _ _).mpr (.inr (.inr (.inr (.inr ⟨b, ⟨a, r, m⟩, f⟩))))
  · rintro ⟨hi, hf, hrw, hww, hwr, hrr⟩
    constructor
    rintro a ⟨b, hb, ret⟩
    cases ret with
    | refl => exact hi.irrefl a hb
    | single e =>
      rcases (G.eco_iff _ _).mp e with r | m | ⟨i, m, r⟩ | ⟨i, r, m⟩ | ⟨i, ⟨j, r, m⟩, f⟩
      · exact hf.irrefl b ⟨a, r, hb⟩
      · exact hww.irrefl b ⟨a, m, hb⟩
      · exact hrw.irrefl b ⟨i, m, a, r, hb⟩
      · exact hwr.irrefl i ⟨a, m, b, hb, r⟩
      · exact hrr.irrefl j ⟨i, m, a, f, b, hb, r⟩

end Cslib.Semantics.WeakMemory.RC11.Execution
