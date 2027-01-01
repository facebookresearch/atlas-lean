/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Blum

@[expose] public section

namespace Cslib.BlumGapWanted

open Cslib.Decidability
open Nat.Partrec (Code)

/-- A computable predicate remains computable under universal quantification over an
initial segment of the natural numbers whose length is computable. -/
theorem computableBall {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f)
    {P : α → ℕ → Prop} (hP : ComputablePred fun z : α × ℕ => P z.1 z.2) :
    ComputablePred fun x => ∀ i < f x, P x i := by
  classical
  let test (a : α) (k : ℕ) : Bool :=
    Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && decide (P a i)) k
  have run : Computable fun a => test a (f a) :=
    Computable.nat_rec hf (.const true) (Primrec.and.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hP.decide.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, run, funext fun a => propext ?_⟩
  suffices ∀ k, (∀ i < k, P a i) ↔ test a k = true from this _
  intro k
  induction k with
  | zero => simp [test]
  | succ k ih =>
    change (∀ i < k + 1, P a i) ↔ (test a k && decide (P a k)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, ← ih]
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩
    · rintro ⟨h, hk⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h i hlt
      · exact hk

private def Gap (Φ : BlumMeasure) (r : ℕ → ℕ) (n b : ℕ) : Prop :=
  ∀ i < n + 1, ∀ m < r b + 1, Φ.cost (Denumerable.ofNat Code i) n = Part.some m → m ≤ b

private theorem computableGap (Φ : BlumMeasure) {r : ℕ → ℕ} (hr : Computable r) :
    ComputablePred fun z : ℕ × ℕ => Gap Φ r z.1 z.2 := by
  classical
  apply computableBall (Primrec.succ.to_comp.comp Computable.fst)
  apply computableBall (Primrec.succ.to_comp.comp (hr.comp (Computable.snd.comp Computable.fst)))
  let e (z : ((ℕ × ℕ) × ℕ) × ℕ) := Nat.pair z.1.2 (Nat.pair z.1.1.1 z.2)
  have he : Computable e := Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst)
    (Primrec₂.natPair.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      Computable.snd)
  have hval := Φ.graph_decidable.decide.comp he
  have hle : Computable (fun z : ((ℕ × ℕ) × ℕ) × ℕ => decide (z.2 ≤ z.1.1.2)) :=
    Primrec.nat_le.decide.to_comp.comp Computable.snd
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hval) hle, ?_⟩
  funext z
  simp [e, imp_iff_not_or]

private theorem exists_gap (Φ : BlumMeasure) (r : ℕ → ℕ) (n : ℕ) : ∃ b, Gap Φ r n b := by
  classical
  -- A bound on all defined costs witnesses existence; it need not be computable.
  let value (i : ℕ) := ((Φ.cost (Denumerable.ofNat Code i) n).toOption).getD 0
  refine ⟨(Finset.range (n + 1)).sup value, fun i hi m _ hm => ?_⟩
  have h : (Φ.cost (Denumerable.ofNat Code i) n).toOption = some m :=
    Option.mem_def.mp (Part.mem_toOption.mpr (hm ▸ Part.mem_some m))
  have eq : value i = m := by simp [value, h]
  exact eq ▸ Finset.le_sup (f := value) (Finset.mem_range.mpr hi)

/-- **The Borodin–Trakhtenbrot gap theorem.** Let $\Phi$ be a Blum measure and let
$r : \mathbb N \to \mathbb N$ be a total recursive function with $n \le r(n)$ for every $n$.
There is a total recursive bound $g$ with the same eventual complexity class as $r \circ g$:
a partial function has a program with defined cost at most $g(n)$ for all sufficiently large
$n$ if and only if it has one with defined cost at most $r(g(n))$ for all sufficiently large $n$.

Source: A. Borodin, *Computational Complexity and the Existence of Complexity Gaps*, Cornell
Technical Report 69-41. The equality of the two classes for the eventual bounds in this
formalization is proved here. -/
theorem blum_gap :
  ∀ (Φ : Cslib.Decidability.BlumMeasure) (r : ℕ → ℕ), Computable r →
    (∀ n, n ≤ r n) →
    ∃ g : ℕ → ℕ, Computable g ∧
      Cslib.Decidability.BlumClass Φ g =
        Cslib.Decidability.BlumClass Φ (fun n ↦ r (g n)) := by
  classical
  intro Φ r hr hinc
  let g (n : ℕ) := Nat.find (exists_gap Φ r n)
  have hg (n : ℕ) : Gap Φ r n (g n) := Nat.find_spec (exists_gap Φ r n)
  refine ⟨g, Computable.find (computableGap Φ hr) (exists_gap Φ r), ?_⟩
  funext f
  apply propext
  constructor
  · exact BlumClass.mono (Filter.Eventually.of_forall fun n => hinc (g n))
  · rintro ⟨c, hc, hcost⟩
    refine ⟨c, hc, ?_⟩
    filter_upwards [hcost, Filter.eventually_ge_atTop (Encodable.encode c)] with n hn hi
    obtain ⟨m, hm, hval⟩ := hn
    refine ⟨m, hg n (Encodable.encode c) (by omega) m (by omega) ?_, hval⟩
    simpa only [Denumerable.ofNat_encode] using hval

end Cslib.BlumGapWanted
