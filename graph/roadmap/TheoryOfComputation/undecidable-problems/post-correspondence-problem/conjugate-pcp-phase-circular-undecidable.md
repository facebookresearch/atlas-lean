# Blank-tape halting reduces to a phase-deterministic circular derivation

There is a fixed deterministic single-tape Turing machine $M$ whose halting set is undecidable and, for every input word $x$, one can effectively construct a normalized machine $N_x$, a finite semi-Thue system $T_x$, and a distinguished nonempty word $w_{0,x}$ such that

$$
\text{$M$ halts on $x$}
\quad\Longleftrightarrow\quad
\text{$N_x$ halts from a blank tape}
\quad\Longleftrightarrow\quad
w_{0,x}\mathrel{\to_{T_x}^+}w_{0,x}.
$$

Here $\to^+$ means a derivation using at least one [one-step rewrite](../string-rewriting-systems/step.md). To obtain $N_x$, give it a fresh initial state $q_\dagger$: from a blank tape its setup transitions write $x$ and enter the initial state of $M$, after which it simulates $M$ on $x$. No transition has target state $q_\dagger$. Thus blank-tape halting varies the machine while preserving the undecidable input-halting problem of the fixed machine $M$.

The semi-Thue simulation uses $w_{0,x}$ for the encoded blank configuration of $N_x$. Since no ordinary simulation or cancellation rule introduces $q_\dagger$, the only rules whose right side can contain the distinguished initial configuration are the restart rules. The doubled system has normal and overlined phases, with ordinary rules paired with their overlined copies and one restart rule switching in each direction. Consequently, a derivation returning to $w_{0,x}$ must pass through the halting cancellation and both phase-switching restarts; an ordinary nonhalting loop cannot by itself return to $w_{0,x}$.

It follows that no algorithm decides this circular-derivation property on the family of pairs $(T_x,w_{0,x})$.

## Depends on

- [One-step rewriting](../string-rewriting-systems/step.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Expansion

The source's construction still needs lower-level pages for the reduction that writes an input on a blank tape, the normalized simulation rules, the cancellation from a halting configuration to the halting word, and the proof that the fresh initial state forces every return to use both restart rules.

## Remarks

Lemma 4.1 calls this an undecidable individual circular word problem for $w_0$ after describing its system and $w_0$ as fixed for a particular machine. Literally, a fixed pair gives one proposition, not a decision problem. The uniform statement above lets $x$ vary and constructs $(N_x,T_x,w_{0,x})$ effectively. The fresh state $q_\dagger$ is also necessary: determinism alone does not prevent an ordinary computation from revisiting its initial configuration without halting.

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: the assertion that blank-tape halting is undecidable, the machine simulation, cancellation and restart rule in Section 2 on p. 4; the doubled phase construction and properties 1–3 in Section 3 on pp. 4–5; and Lemma 4.1 on p. 5 of the published version. The fresh-start normalization above corrects the return-to-start implication left implicit there.
