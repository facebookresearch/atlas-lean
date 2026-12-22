# Stopping of Conway functions is undecidable

No algorithm decides whether the iteration of a given Conway function starting at $2$ eventually reaches $1$, even when the input is restricted to functions fixing $1$ and mapping $2$ to $3$.

**Theorem.** The [Conway function stopping problem](conway-functions.md) is undecidable: no multi-stack Turing machine decides, given a finite sequence of positive integers $\gamma, \alpha_0, \beta_0, \dots, \alpha_{\gamma-1}, \beta_{\gamma-1}$ with $\beta_k \mid \gamma$ and $\beta_k \mid k\alpha_k$ for all $0 \le k < \gamma$, whether the Conway function $F$ defined by the sequence satisfies $F^m(2) = 1$ for some $m \in \mathbb{N}$. The problem remains undecidable when restricted to sequences whose Conway function satisfies $F(1) = 1$ and $F(2) = 3$.

## Depends on

- [Conway functions](conway-functions.md)
- [Decidability by multi-stack machines](../decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Jung, Lutz and Marcinkowski state this undecidability as well known (Theorem 3, KR 2022, p. 199) and restrict without loss of generality to sequences satisfying $F(1) = 1$ and $F(2) = 3$ in the paragraph following Theorem 3, citing Gogacz and Marcinkowski (2014) and Conway (1972) (not read; unverified). A good expansion breaks down a complete proof by reducing from halting of counter machines or from the input-$2$ halting problem for [Fractran programs](fractran-programs.md) (which is $\Sigma^0_1$-complete by Endrullis and Hendriks, Proposition 2.3 of arXiv:1207.2336v1), and explicitly establishes the restriction to sequences with $F(1) = 1$ and $F(2) = 3$.

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 1 (p. 196) and Section 4.2 (Theorem 3 and the following paragraph on $F(1) = 1$ and $F(2) = 3$, p. 199); also read in the full version arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 4.2.
- Tomasz Gogacz and Jerzy Marcinkowski, "All-Instances Termination of Chase is Undecidable", in *Automata, Languages, and Programming (ICALP 2014), Part II*, Lecture Notes in Computer Science 8573, Springer, 2014, pp. 293–304, <https://doi.org/10.1007/978-3-662-43951-7_25>; read as arXiv:1401.4840v2, <https://arxiv.org/abs/1401.4840v2>, Sections 3.2 and 3.3 (the halting problem for deterministic three-counter machines and its encoding as a Conway function).
- Jörg Endrullis and Dimitri Hendriks, "On Periodically Iterated Morphisms", in *Proceedings of the Joint Meeting of the 23rd EACSL Annual Conference on Computer Science Logic and the 29th Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, ACM, 2014, pp. 1–10, <https://doi.org/10.1145/2603088.2603152>; read as arXiv:1207.2336v1, <https://arxiv.org/abs/1207.2336v1>, Section 2, Proposition 2.3 ($\Sigma^0_1$-completeness of the input-$2$ halting problem for Fractran programs).
- J. H. Conway, "Unpredictable iterations", in *Proceedings of the 1972 Number Theory Conference*, University of Colorado, Boulder, 1972, pp. 49–52 (not read; unverified).
