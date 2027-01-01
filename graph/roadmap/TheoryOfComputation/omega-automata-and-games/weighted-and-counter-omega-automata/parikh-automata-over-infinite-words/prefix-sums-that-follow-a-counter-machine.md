# Prefix sums that follow a counter machine

Let $M$ be a [deterministic counter machine](../../../equivalence-of-models/counter-machines/infinite-runs-from-arbitrary-configurations.md) with $k\ge1$ counters. Let $\varepsilon_1,\dots,\varepsilon_k$ be the unit vectors of $\mathbb N^k$. The automaton $\mathcal S_M$ reads words over the alphabet $\{+,-,0\}$. Each of its transitions has a letter and is labelled with a vector $(s,I,D)\in\mathbb N^{1+k+k}$, which is not part of the input. Its states are the pairs $(q,e)$ of a line $q$ of $M$ and a number $e\in\{0,\dots,k\}$. In a state $(q,e)$ it has the following transitions, where $[x]\in\{0,\dots,k\}$ is the residue of $x$ modulo $k+1$:

- if line $q$ adds one to the counter $c$ and goes to line $q'$: with the letter $+$ and the vector $([-e],\varepsilon_c,0)$ to $(q',0)$;
- if line $q$ tests the counter $c$: with the letter $0$ and the vector $([c-e],0,0)$ to $(q_0,c)$, where $q_0$ is the line for the value zero, and with the letter $-$ and the vector $([-e],0,\varepsilon_c)$ to $(q_1,0)$, where $q_1$ is the line after the subtraction;
- if line $q$ halts: none.

So $\mathcal S_M$ has at most one transition for each state and letter. Let $C=C_0\cup\dots\cup C_k$ with

$$
C_e=\{(s,I,D):\ s\equiv e\ (\mathrm{mod}\ k+1),\ I_c\ge D_c\text{ for all }c,\ I_e=D_e\text{ if }e\ge1\}.
$$

Each $C_e$ is a linear set, so $C$ is [semilinear](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md).

Consider an infinite run of $\mathcal S_M$ with the states $(q_n,e_n)$, $n\ge0$, and let $w_n\in\mathbb N^{1+2k}$ be the vector of its transition from $(q_n,e_n)$ to $(q_{n+1},e_{n+1})$. Let $\Phi_n=(s_n,I_n,D_n)\in\mathbb N^{1+2k}$, $n\ge0$, be the accumulated vectors from a start vector $\Phi_0$, so $\Phi_{n+1}=\Phi_n+w_n$ for all $n$. Suppose that $s_0\equiv e_0\ (\mathrm{mod}\ k+1)$. Then:

1. if $\Phi_n\in C$ for all $n\ge0$, then for every $n$ there is a unique $x_n\in\mathbb N^k$ with $I_n=D_n+x_n$, and the configurations $(q_n,x_n)$, $n\ge0$, are the infinite run of $M$ from the configuration $(q_0,x_0)$;
2. conversely, if the run of $M$ from a configuration $(q,x)$ is infinite, then for $(q_0,e_0)=(q,0)$ and every $\Phi_0=(s,I,D)$ with $s\equiv0\ (\mathrm{mod}\ k+1)$ and $I=D+x$ there is exactly one such run of $\mathcal S_M$ with $\Phi_n\in C$ for all $n$.

## Depends on

- [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)
- [Counter machines and their configurations](../../../equivalence-of-models/counter-machines/infinite-runs-from-arbitrary-configurations.md)
- [Semilinear set](../../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Expansion

The first coordinate records modulo $k+1$ which counter was tested to be zero in the last step, as the set $C$ sees only the sums and not the state. The proof is an induction on $n$. A source check compares the construction with the cited lemma.

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, "Parikh Automata over Infinite Words", in *42nd IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2022)*, Leibniz International Proceedings in Informatics 250, 2022, article 40, doi:[10.4230/LIPIcs.FSTTCS.2022.40](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), Lemma 3 (not read; unverified), for a reduction from two-counter machines to deterministic Parikh automata, as background.

The construction in this form and its proof are derived here.
