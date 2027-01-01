# The boundedness problem for analytic machines is not decidable relative to the real halting problem

Whether an analytic machine, a real-number machine printing a finite or infinite sequence of vectors, produces a bounded sequence on a given
input can be semidecided, but not decided, by a Blum-Shub-Smale machine with access to the real halting problem.

**Proposition.** Let $\mathbb{H}$ be the BSS halting problem, as in [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md), and let

$$
\mathbb{B} = \{(\langle \mathcal{M} \rangle, \vec x) : \mathcal{M} \text{ on input } \vec x \text{ produces a bounded sequence}\}
$$

be the *boundedness problem* for [analytic machines](analytic-machines.md), where a finite output sequence counts as bounded and machines are encoded by constant-free codes $\langle \mathcal{M} \rangle$ as for $\mathbb{H}$, any real constants being part of the input.

1. A BSS machine with oracle access to $\mathbb{H}$ can semidecide $\mathbb{B}$.
2. No BSS machine with oracle access to $\mathbb{H}$ decides $\mathbb{B}$. More precisely, $\mathbb{H}^{\mathbb{H}} \preceq \mathbb{B}$.

So $\mathbb{B}$ lies at the level of $\mathbb{H}^{\mathbb{H}}$ in the arithmetical hierarchy over the reals: it is semidecidable relative to $\mathbb{H}$, hence
BSS many-one reducible to $\mathbb{H}^{\mathbb{H}}$ by Cucker's characterization, and $\mathbb{H}^{\mathbb{H}}$ reduces to it.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](blum-shub-smale-machines-their-halting-problems.md)
- [Analytic machines](analytic-machines.md)

## Proof depends on

- [An exists-forall form for halting with the real halting oracle](exists-forall-form-of-oracle-bss-halting.md)
- [Oracle search for an exists-forall witness over the reals](oracle-bss-search-for-an-exists-forall-witness.md)

## Sources

- T. Gärtner and M. Ziegler, "Real analytic machines and degrees", *Logical Methods in Computer Science* 7(3), paper 11, 2011, doi:10.2168/LMCS-7(3:11)2011; read in arXiv:1006.0398v3: the definition of $\mathbb{B}$ and Proposition 3.2 with its proof in Section 3.1, and Fact 1.3 (Cucker's characterization of semidecidability relative to $\mathbb{H}$).
