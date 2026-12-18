/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Games.ArenaMemory
public import CSLibExt.Foundations.Data.OmegaSequence.MinParity

/-!
# Min-parity and max-parity games after reversing priorities

Parity games are stated with two conventions for the winner of a play. Under the *min-parity*
condition the even player wins when the least priority occurring infinitely often is even; under
the *max-parity* condition, that of `Cslib.Games.ParityGame` and `Cslib.ωSequence.ParityEven`, when
the largest one is. With priorities at most `d` and an even `D ≥ d`, replacing each priority `n` by
`D - n` exchanges the two conditions, so results stated with one convention transfer to the other.

* `Cslib.Games.minParity_maxParity_reversed`: for a parity game, a play's least infinitely
  occurring priority is even (odd) iff the play is won by the even (odd) player of the game with
  reversed priorities, so a positional strategy wins under the min-parity condition iff it wins in
  the reversed game; on an arena with edge colours at most `d`, the min-parity condition of the
  colours is the max-parity condition of the reversed colours, so every strategy, with or without
  memory, wins for one iff it wins for the other, and the winning regions agree.

## References

* [M. Jurdziński, *Small progress measures for solving parity games* (§2)][jurdzinski2000small]
* [E. Grädel and I. Walukiewicz, *Positional determinacy of games with infinitely many priorities*
  (§2, p. 5)][graedel2006positional]
-/

@[expose] public section

namespace Cslib.Games

open ωSequence

universe u v w

-- With bounded priorities, the least priority occurring infinitely often is odd iff the reversed
-- sequence satisfies the odd max-parity condition.
private theorem exists_odd_isLeast_infOcc_iff_parityOdd_map_const_sub {ps : ωSequence ℕ}
    {d D : ℕ} (hb : ∀ k, ps k ≤ d) (hdD : d ≤ D) (hD : Even D) :
    (∃ n, Odd n ∧ IsLeast (infOcc ps) n) ↔ ParityOdd (ps.map (D - ·)) := by
  have hbD : ∀ k, (ps.map (D - ·)) k ≤ D := fun k => Nat.sub_le D (ps k)
  rw [parityOdd_iff_not_parityEven hbD,
    ← exists_even_isLeast_infOcc_iff_parityEven_map_const_sub hb hdD hD]
  obtain ⟨m, -, hm⟩ := exists_isLeast_infOcc hb
  constructor
  · rintro ⟨n, hn, hleast⟩ ⟨k, hk, hkleast⟩
    rw [hleast.unique hkleast] at hn
    exact Nat.not_even_iff_odd.mpr hn hk
  · intro h
    exact ⟨m, Nat.not_even_iff_odd.mp fun hme => h ⟨m, hme, hm⟩, hm⟩

/-- **Min-parity and max-parity games have the same winners after reversing priorities.** Let
$d \le D$ be natural numbers with $D$ even.

1. (Plays.) Let $G$ be a parity game (`ParityGame`) whose priorities $p(v)$ are at most $d$, and
   let $G'$ be the parity game with the same positions, owners and moves and with the priorities
   $p'(v) = D - p(v)$. For every infinite sequence of positions $\pi_0 \pi_1 \pi_2 \dots$, the
   least priority occurring infinitely often in $p(\pi_0) p(\pi_1) p(\pi_2) \dots$ is even if and
   only if the sequence is won by the even player in $G'$, under the max-parity condition
   (`WonBy`), and it is odd if and only if the sequence is won by the odd player in $G'$.
2. (Positional strategies.) For each player, a positional strategy $\sigma$ of that player in $G$
   (`PositionalStrategy`) wins from a position $v$ under the min-parity condition, that is, every
   play of $G$ from $v$ conforming to $\sigma$ has an even least priority occurring infinitely
   often (for the even player), respectively an odd one (for the odd player), if and only if
   $\sigma$, as a strategy of $G'$, wins from $v$ in $G'$ (`WinsFrom`).
3. (Arenas.) Let $A$ be an arena (`Arena`) whose edges $e$ carry colours $c(e) \le d$; priorities
   $p$ on the vertices are the colouring $c(e) = p(\mathrm{source}(e))$. The min-parity condition
   of $c$, the set of plays whose least colour occurring infinitely often is even, equals the
   max-parity condition (`ParityEven`) of the colouring $e \mapsto D - c(e)$ (`condition`).
   Consequently, for each player, every strategy (`Strategy`), whether or not it uses memory, wins
   from a vertex for one condition if and only if it wins from that vertex for the other
   (`WinsFrom`), and the two conditions give each player the same winning region
   (`winningRegion`).

Since every priority and colour is at most $d \le D$, the natural-number subtractions $D - p(v)$
and $D - c(e)$ do not truncate.

Source: [M. Jurdziński, *Small progress measures for solving parity games*
(§2)][jurdzinski2000small], for parity games with the min-parity condition and positional
strategies; [E. Grädel and I. Walukiewicz, *Positional determinacy of games with infinitely many
priorities* (§2, p. 5)][graedel2006positional], for the remark that with finitely many priorities
the min-parity and max-parity conditions are used interchangeably. The reversal of priorities, and
its consequences for strategies and winning regions, are derived here. -/
theorem minParity_maxParity_reversed {d D : ℕ} (hdD : d ≤ D) (hD : Even D) :
    (∀ {Pos : Type u} (G : ParityGame Pos), (∀ v, G.priority v ≤ d) →
      let G' : ParityGame Pos := { G with priority := fun v => D - G.priority v }
      (∀ π : ωSequence Pos,
        ((∃ n, Even n ∧ IsLeast (infOcc (π.map G.priority)) n) ↔ G'.WonBy .even π) ∧
        ((∃ n, Odd n ∧ IsLeast (infOcc (π.map G.priority)) n) ↔ G'.WonBy .odd π)) ∧
      (∀ (σ : G.PositionalStrategy .even) (v : Pos),
        (∀ π, G.IsPlay π → π 0 = v → ParityGame.Conforms σ π →
            ∃ n, Even n ∧ IsLeast (infOcc (π.map G.priority)) n) ↔
          ParityGame.WinsFrom (⟨σ.next, σ.legal⟩ : G'.PositionalStrategy .even) v) ∧
      ∀ (σ : G.PositionalStrategy .odd) (v : Pos),
        (∀ π, G.IsPlay π → π 0 = v → ParityGame.Conforms σ π →
            ∃ n, Odd n ∧ IsLeast (infOcc (π.map G.priority)) n) ↔
          ParityGame.WinsFrom (⟨σ.next, σ.legal⟩ : G'.PositionalStrategy .odd) v) ∧
    ∀ (A : Arena.{v, w}) (c : A.Edge → ℕ), (∀ e, c e ≤ d) →
      Arena.condition c {ps | ∃ n, Even n ∧ IsLeast (infOcc ps) n} =
          Arena.condition (fun e => D - c e) {ps | ParityEven ps} ∧
      (∀ (p : Player) (σ : A.Strategy p) (x : A.Vertex),
        Arena.WinsFrom (Arena.condition c {ps | ∃ n, Even n ∧ IsLeast (infOcc ps) n}) σ x ↔
          Arena.WinsFrom (Arena.condition (fun e => D - c e) {ps | ParityEven ps}) σ x) ∧
      ∀ p : Player,
        Arena.winningRegion (Arena.condition c {ps | ∃ n, Even n ∧ IsLeast (infOcc ps) n}) p =
          Arena.winningRegion (Arena.condition (fun e => D - c e) {ps | ParityEven ps}) p := by
  refine ⟨fun {Pos} G hG => ?_, fun A c hc => ?_⟩
  · intro G'
    have hplay : ∀ π : ωSequence Pos,
        ((∃ n, Even n ∧ IsLeast (infOcc (π.map G.priority)) n) ↔ G'.WonBy .even π) ∧
        ((∃ n, Odd n ∧ IsLeast (infOcc (π.map G.priority)) n) ↔ G'.WonBy .odd π) := fun π =>
      ⟨exists_even_isLeast_infOcc_iff_parityEven_map_const_sub (fun k => hG (π k)) hdD hD,
        exists_odd_isLeast_infOcc_iff_parityOdd_map_const_sub (fun k => hG (π k)) hdD hD⟩
    refine ⟨hplay, fun σ v => ?_, fun σ v => ?_⟩
    · exact forall_congr' fun π => imp_congr_right fun _ => imp_congr_right fun _ =>
        imp_congr_right fun _ => (hplay π).1
    · exact forall_congr' fun π => imp_congr_right fun _ => imp_congr_right fun _ =>
        imp_congr_right fun _ => (hplay π).2
  · have hcond : Arena.condition c {ps | ∃ n, Even n ∧ IsLeast (infOcc ps) n} =
        Arena.condition (fun e => D - c e) {ps | ParityEven ps} := Set.ext fun π =>
      exists_even_isLeast_infOcc_iff_parityEven_map_const_sub (fun k => hc (π.edges k)) hdD hD
    exact ⟨hcond, fun p σ x => by rw [hcond], fun p => by rw [hcond]⟩

end Cslib.Games
