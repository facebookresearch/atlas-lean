# The history-writing game for two players with private signals

Let $M$ be a deterministic Turing machine with one tape, infinite in both directions, state set $Q$, start state $q_0$ and tape alphabet $\Gamma$ with blank symbol $B$, and let $w=w_1\cdots w_k$ be an input word.

**Histories.** A *framed configuration* is a nonempty word over $\Gamma\cup(Q\times\Gamma)$ with exactly one letter in $Q\times\Gamma$, which marks the head position and the state; all tape cells outside the frame are blank. It is *halting* if $M$ halts in it. It is *initial* for $w$ if it has the form $B^r(q_0,w_1)w_2\cdots w_kB^s$ with $r,s\ge0$, where $(q_0,B)$ replaces $(q_0,w_1)\cdots w_k$ if $w$ is empty. For framed configurations $c,c'$ of the same length write $c\to c'$ if $c$ is not halting and one step of $M$ from $c$ keeps the head in the frame and gives $c'$. A *transcript* is a word

$$
c_0\,\#\,c_1\,\#\cdots\#\,c_t\,\$
$$

of framed configurations, not necessarily of the same length, in which $c_0$ is initial for $w$, the configurations $c_0,\dots,c_{t-1}$ are not halting and $c_t$ is halting.

**Moves.** Two team players $0$ and $1$ play against an adversary, who sees everything. In each round the adversary privately tells each player either *write* or *pause*. A player who has written $\$$ is *done*. In a given round a player is *idle* if it is done or told to pause. Then each player, knowing only its own signals so far, answers: a player who is not idle writes one letter of $\Gamma\cup(Q\times\Gamma)\cup\{\#,\$\}$ after its earlier letters, and an idle player either raises an alarm or does not.

**Rules.** After each round the following rules are applied in this order.

1. If the word written by one of the players is not a prefix of a transcript, the adversary wins.
2. Let an idle player $p$ raise an alarm. If the other player was idle in at least one round of the current block of consecutive rounds in which $p$ is idle, this round included, the team wins; otherwise the adversary wins.
3. The adversary wins if one of these comparisons fails.
    - *Same pace.* As long as both players have written in exactly the same rounds, their letters agree.
    - *One letter ahead.* Suppose that both players have written in the same rounds, each has written nothing or a word ending in $\#$, then $p$ writes one letter alone, and from then on both write in the same rounds. As long as this lasts, each letter of the other player equals the letter that $p$ wrote just before.
    - *One configuration ahead.* Suppose again that both have written in the same rounds and each has written nothing or a word ending in $\#$, then $p$ writes alone exactly one framed configuration followed by $\#$, and then both write in the same rounds. Let $c$ be the next framed configuration that the other player writes and $c'$ the one that $p$ writes meanwhile. Then both have the same length and $c\to c'$.
4. If both players are done, the team wins.

Rounds in which nobody writes are allowed in all three comparisons. A play that never ends is not a win for the team. The team has a **forced win** if the two players have strategies, each depending on its own signals only, with which the team wins against every adversary.

## Depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md), for the machine model

## Expansion

Find a published version of this game with a locator; the source of the undecidability theorem recalls only the result. The rules can be checked by a finite automaton, since the comparison $c\to c'$ needs only three neighbouring letters at a time.

## Sources

- M. Coulombe and J. Lynch, "Characterizing the decidability of finite state automata team games with communication", in *GandALF 2022*, Electronic Proceedings in Theoretical Computer Science 370, pp. 213–228, 2022, doi:10.4204/EPTCS.370.14; in the numbering of arXiv:2209.10324v1, Definition 1 in Section 1.1 (not read; unverified), for team games with private information against an adversary who sees everything.
- The game with these rules is defined here.
