# Nondeterministic Turing machines accepting infinite words

A nondeterministic Turing machine accepts an infinite word when it has a run that scans the whole tape, returns to no cell infinitely often, and meets an acceptance condition on the states it visits.

A *nondeterministic Turing machine* is a tuple $M=(Q,\Sigma,\Gamma,\delta,q_0)$ with $Q$ a finite set of states, $\Sigma$ a finite input alphabet, $\Gamma\supseteq\Sigma$ a finite tape alphabet, $q_0\in Q$ the initial state and $\delta$ a map from $Q\times\Gamma$ to subsets of $Q\times\Gamma\times\{L,R,S\}$. A *configuration* is a triple $(q,\alpha,i)$ with $q\in Q$, $\alpha\in\Gamma^\omega$ the tape content, with cells numbered from $1$, and $i\ge1$ the head position. One *step* leads from $(q,\alpha,i)$ to $(q',\alpha',i')$ for some $(q',\gamma,d)\in\delta(q,\alpha(i))$, where $\alpha'$ agrees with $\alpha$ except that $\alpha'(i)=\gamma$, and $i'=i-1$, $i+1$ or $i$ for $d=L$, $R$ or $S$, except that a left move at cell $1$ leaves the head at cell $1$; the source takes the step relation as usual, and this rule at the left end is a convention of this page. A *run* of $M$ on $w\in\Sigma^\omega$ is a sequence $(q_k,\alpha_k,j_k)_{k\ge1}$ of configurations with $(q_1,\alpha_1,j_1)=(q_0,w,1)$ in which each configuration follows from the previous one by one step. The run is *complete* if its head positions are unbounded, that is, for every $n\ge1$ some $j_k\ge n$, and *oscillating* if some position is the head position infinitely often.

For $F\subseteq Q$, the $\omega$-language *accepted* by $(M,F)$ is the set of $\sigma\in\Sigma^\omega$ with a complete, non-oscillating run on $\sigma$ all of whose states lie in $F$; the $\omega$-language *Büchi-accepted* by $(M,F)$ is the set of $\sigma\in\Sigma^\omega$ with a complete, non-oscillating run on $\sigma$ whose state lies in $F$ for infinitely many indices.

For $\Sigma=\{a,b\}$, $M_z$ is the machine of index $z\in\mathbb N$ in a fixed effective numbering of the nondeterministic Turing machines over $\Sigma$, each with its set of accepting states and the first of the two acceptance conditions above, and $L(M_z)\subseteq\Sigma^\omega$ is the $\omega$-language it accepts.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for effective numberings

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Cohen and Gold show that the two acceptance conditions accept the same class of $\omega$-languages, and that every machine can be replaced effectively by one with the same acceptance condition that accepts the same $\omega$-language and all of whose runs are complete and non-oscillating (as recalled by Finkel in Section 5, after Definition 5.3, from Cohen and Gold, Theorems 8.2 and 8.6 (not read; unverified)).

## Sources

- O. Finkel, "Highly Undecidable Problems about Recognizability by Tiling Systems", *Fundamenta Informaticae* 91(2):305–323, 2009, doi:[10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045) (not read; unverified); read in arXiv:0811.3704v1, whose numbering is used here: Definitions 5.1, 5.2 and 5.3, and Section 5 before Lemma 5.4 for the numbering.
- R. Cohen and A. Gold, "ω-computations on Turing machines", *Theoretical Computer Science* 6 (1978) 1–23, Theorems 8.2 and 8.6 (not read; unverified).
