/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.CertificateSynthesis
public import CSLibExt.Computability.Automata.Register.OrderedAtoms

public section

namespace Cslib.Automata.Register.CertificateSynthesisTests

open Cslib.Nominal Cslib.Language

/-! ### Labeled certificates -/

-- A configuration holding `3` with an `inl`-label is in the certificate of the tuple `(3, 5)`, and
-- its translate is in the certificate of the translated tuple.
example : (⟨(), fun _ => some 3⟩ : Config Unit ℕ 1) ∈
    labeledCert (Sum.inl : Unit → Unit ⊕ Unit) (fun i : Fin 2 => if i = 0 then 3 else 5)
      (fun _ => {Sum.inl ()}) :=
  ⟨0, rfl, rfl⟩

example (g : RelAut (eqStructure ℕ)) :
    g • (⟨(), fun _ => some 3⟩ : Config Unit ℕ 1) ∈
      labeledCert (Sum.inl : Unit → Unit ⊕ Unit) (g • fun i : Fin 2 => if i = 0 then 3 else 5)
        (fun _ => {Sum.inl ()}) :=
  smul_mem_labeledCert ⟨0, rfl, rfl⟩ g

/-! ### A complementing pair of one-register automata over `(ℚ, ≤)` -/

/-- One state, one rule storing every input atom; accepting states `acc`. -/
def storeAll (acc : Set Unit) : RegisterAutomaton (orderStructure ℚ) Unit Unit 1 where
  init := {()}
  accept := acc
  rules := {⟨(), (), .top, some 0, ()⟩}
  rules_finite := Set.finite_singleton _

theorem storeAll_reachable_nonempty (acc : Set Unit) (w : List (Unit × ℚ)) :
    ((storeAll acc).reachable w).Nonempty := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨Config.init (), (), rfl, .nil _⟩
  | append_singleton w p ih =>
    obtain ⟨c, hc⟩ := ih
    rw [RegisterAutomaton.reachable_append_singleton]
    exact ⟨⟨(), Config.update c.regs (some 0) p.2⟩, c, hc, ⟨(), (), .top, some 0, ()⟩, rfl,
      rfl, Subsingleton.elim _ _, rfl, ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩,
      rfl⟩

theorem storeAll_language_univ : (storeAll Set.univ).language = Set.univ := by
  ext w
  obtain ⟨c, hc⟩ := storeAll_reachable_nonempty Set.univ w
  exact ⟨fun _ => Set.mem_univ w, fun _ => ⟨c, hc, Set.mem_univ _⟩⟩

theorem storeAll_language_empty :
    (storeAll ∅).language = (Set.univ : Language (Unit × ℚ))ᶜ := by
  ext w
  exact ⟨fun ⟨_, _, h⟩ => absurd h (Set.notMem_empty _), fun h => absurd (Set.mem_univ w) h⟩

theorem storeAll_def (acc : Set Unit) (w : List (Unit × ℚ)) (hw : w ≠ []) :
    ∀ c ∈ (storeAll acc).reachable w, (c.regs 0).isSome := by
  obtain ⟨w', p, rfl⟩ := List.eq_nil_or_concat w |>.resolve_left hw
  rw [List.concat_eq_append, RegisterAutomaton.reachable_append_singleton]
  rintro c ⟨c₀, -, t, ht, -, -, -, -, hregs⟩
  change t = ⟨(), (), .top, some 0, ()⟩ at ht
  subst ht
  rw [hregs]
  simp [Config.update]

/-! ### The successor-and-shrink step -/

-- One step from the initial configurations of the pair, using the WQO bound over `(ℚ, ≤)`.
example (p : Unit × ℚ) :
    ∃ (K₀ : ℕ) (d' : ℕ) (_ : d' ≤ max 1 K₀) (v' : Fin d' → ℚ) (_ : Fin d' ↪ Fin (max 1 K₀))
      (P' : Fin d' → Set (Unit ⊕ Unit)) (_ : Option (Fin (max 1 K₀))),
      CertValid (storeAll Set.univ) (storeAll ∅) v' P' ∧
      labeledCert Sum.inl v' P' ⊆
        (storeAll Set.univ).post ((storeAll Set.univ).reachable []) p := by
  obtain ⟨K₀, hK⟩ := exists_bounded_dominated_reachable admitsWQO_orderStructure
    (storeAll Set.univ) (storeAll ∅) (storeAll_def _) (storeAll_def _)
  obtain ⟨d', hd', v', ρ', P', st, hval, hA, -, -⟩ :=
    exists_shrink_step (storeAll Set.univ) (storeAll ∅) (storeAll_def _) (storeAll_def _)
      (Nat.le_max_right 1 K₀) hK (fun i : Fin 0 => i.elim0) ⟨fun i => i.elim0, fun i => i.elim0⟩
      _ _ (by rintro c ⟨q₀, -, hr⟩; cases hr; exact Or.inl rfl)
      (by rintro c ⟨q₀, -, hr⟩; cases hr; exact Or.inl rfl) subset_rfl subset_rfl p
  exact ⟨K₀, d', hd', v', ρ', P', st, hval, hA⟩

/-! ### Theorem 2 without least supports -/

-- Over `(ℚ, ≤)`, from the structural conditions WQO, oligomorphicity and quantifier-free orbit
-- guards only.
example {L : Language (Unit × ℚ)} (h₁ : IsOneNRARecognizable (orderStructure ℚ) L)
    (h₂ : IsOneNRARecognizable (orderStructure ℚ) Lᶜ) :
    IsDRARecognizable (orderStructure ℚ) L ∧ IsDRARecognizable (orderStructure ℚ) Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_qfOrbitGuards admitsWQO_orderStructure
    oligomorphic_orderStructure qfOrbitGuards_orderStructure h₁ h₂

-- End to end on a concrete complementing pair over `(ℚ, ≤)`.
example : IsDRARecognizable (orderStructure ℚ) (Set.univ : Language (Unit × ℚ)) ∧
    IsDRARecognizable (orderStructure ℚ) (Set.univ : Language (Unit × ℚ))ᶜ :=
  oneNra_and_coOneNra_imp_dra_of_qfOrbitGuards admitsWQO_orderStructure
    oligomorphic_orderStructure qfOrbitGuards_orderStructure
    ⟨Unit, inferInstance, storeAll Set.univ, storeAll_language_univ⟩
    ⟨Unit, inferInstance, storeAll ∅, storeAll_language_empty⟩

-- The certificate automaton directly, with an explicit bound from WQO.
example : IsDRARecognizable (orderStructure ℚ) (Set.univ : Language (Unit × ℚ)) := by
  obtain ⟨K₀, hK⟩ := exists_bounded_dominated_reachable admitsWQO_orderStructure
    (storeAll Set.univ) (storeAll ∅) (storeAll_def _) (storeAll_def _)
  exact draRecognizable_of_bounded_dominated_reachable oligomorphic_orderStructure
    qfOrbitGuards_orderStructure (storeAll Set.univ) (storeAll ∅) storeAll_language_univ
    storeAll_language_empty (storeAll_def _) (storeAll_def _) hK

-- Any countable dense linear order without endpoints.
example {α S : Type*} [LinearOrder α] [Countable α] [DenselyOrdered α] [NoMinOrder α]
    [NoMaxOrder α] [Nonempty α] [Finite S] {L : Language (S × α)}
    (h₁ : IsOneNRARecognizable (orderStructure α) L)
    (h₂ : IsOneNRARecognizable (orderStructure α) Lᶜ) :
    IsDRARecognizable (orderStructure α) L ∧ IsDRARecognizable (orderStructure α) Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_qfOrbitGuards admitsWQO_orderStructure
    oligomorphic_orderStructure qfOrbitGuards_orderStructure h₁ h₂

-- The general statement: no support-intersection hypothesis appears.
example {Sig : ℕ → Type*} {Atom S : Type*} [Finite S] {M : RelStructure Sig Atom}
    (hwqo : AdmitsWQO M) (holigo : Oligomorphic M) (hguards : QFOrbitGuards M)
    {L : Language (S × Atom)} (h₁ : IsOneNRARecognizable M L)
    (h₂ : IsOneNRARecognizable M Lᶜ) :
    IsDRARecognizable M L ∧ IsDRARecognizable M Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_qfOrbitGuards hwqo holigo hguards h₁ h₂

end Cslib.Automata.Register.CertificateSynthesisTests

end
