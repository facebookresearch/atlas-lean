# An erasing PD0L system is productive exactly when a given Fractran program runs forever from 2

Every Fractran program can be turned into an erasing PD0L system that generates an infinite word exactly when the program does not halt on the starting value $2$.

Let $F$ be a [Fractran program](../../../computability/generalized-collatz-problem/fractran-programs.md) with $k$ fractions, let $d \ge 1$ be the least common denominator of its fractions, and write $F = \frac{n_1}{d}, \dots, \frac{n_k}{d}$ with positive integers $n_j$. For $0 \le i \le d - 1$ let $\psi(i)$ be the least $j \in \{1, \dots, k\}$ with $i n_j / d \in \mathbb{N}$, undefined when there is no such $j$. Let $\mathcal{H}_F = (\Gamma, H, \mathtt{s})$ be the [PD0L system](periodically-iterated-morphisms-pd0l-systems.md) over $\Gamma = \{\mathtt{s}, \sqcup, \mathtt{a}, \mathtt{A}, \mathtt{b}, \mathtt{B}\}$ with seed $\mathtt{s}$ and $H = (h_0, \dots, h_{d-1})$, where for $0 \le i \le d - 1$

- $h_i(\mathtt{s}) = \mathtt{s} \sqcup^{d-1} \mathtt{a} \mathtt{a} \mathtt{b} \sqcup^{d-1}$ and $h_i(\sqcup) = \varepsilon$;
- $h_i(\mathtt{a}) = \mathtt{A} \sqcup^{d-1}$ if $i = d - 1$, and $h_i(\mathtt{a}) = \varepsilon$ otherwise;
- $h_i(\mathtt{b}) = \mathtt{B} \sqcup^{d-1-i}$;
- $h_i(\mathtt{A}) = \mathtt{a}^{n_{\psi(i)}}$ and $h_i(\mathtt{B}) = \mathtt{a}^{i n_{\psi(i)} / d}\, \mathtt{b} \sqcup^{d-1}$ if $\psi(i)$ is defined, and $h_i(\mathtt{A}) = h_i(\mathtt{B}) = \varepsilon$ otherwise.

**Lemma (Endrullis and Hendriks).** For every such $F$, the system $\mathcal{H}_F$ is productive exactly when $F$ does not halt on $2$.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)

## Proof depends on

None.

## Sources

- J. Endrullis and D. Hendriks, "On periodically iterated morphisms", in *Proceedings of the Joint Meeting of the 23rd EACSL Annual Conference on Computer Science Logic and the 29th Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, ACM, 2014, pp. 1–10, doi:10.1145/2603088.2603152; read in arXiv:1207.2336v1: Definition 3.1 (pp. 12–13), with $\psi$ from Definition 2.1 (p. 10), and Lemma 3.5 (pp. 15–16) with Lemmas 3.2 and 3.4 (pp. 13 and 15), in the numbering of that version.
