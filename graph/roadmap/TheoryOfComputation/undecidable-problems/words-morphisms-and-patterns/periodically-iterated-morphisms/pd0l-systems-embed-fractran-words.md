# Non-erasing PD0L systems prefix embed the words computed by Fractran programs

For every Fractran program that computes an infinite binary word, a non-erasing PD0L system built from it generates a word in which every prefix of the computed word appears between two marker letters, and the letters $0$ and $1$ appear nowhere else.

Let $\Sigma \subseteq \Gamma$ be alphabets with letters $\mathtt{l}, \mathtt{r} \in \Gamma \setminus \Sigma$, and let $w \in \Sigma^\omega$ and $u \in \Gamma^\omega$. The word $w$ is *prefix embedded* in $u$ if

1. for every finite prefix $v$ of $w$, the word $\mathtt{l}\, v\, \mathtt{r}$ occurs in $u$;
2. whenever $\mathtt{l}\, v\, \mathtt{r}$ occurs in $u$ with $v \in (\Gamma \setminus \{\mathtt{r}\})^*$, the word $v$ is a prefix of $w$;
3. every occurrence in $u$ of a letter of $\Sigma$ lies inside an occurrence of a factor $\mathtt{l}\, v\, \mathtt{r}$ with $v \in (\Gamma \setminus \{\mathtt{r}\})^*$.

Let $F$ be a [Fractran program](../../../computability/generalized-collatz-problem/fractran-programs.md) with $k$ fractions, let $d$ be the least common multiple of $15$ and of the denominators of its fractions in lowest terms, so that $3$ and $5$ divide $d$, and write $F = \frac{n_1}{d}, \dots, \frac{n_k}{d}$ with positive integers $n_j$. For $0 \le i \le d - 1$ let $\psi(i)$ be the least $j \in \{1, \dots, k\}$ with $i n_j / d \in \mathbb{N}$, undefined when there is no such $j$. Let $\mathcal{H}_F = (\Gamma, H, \mathtt{s})$ be the [PD0L system](periodically-iterated-morphisms-pd0l-systems.md) over

$$
\Gamma = \{\mathtt{s}, \sqcup, \circ, \mathtt{a}, \mathtt{A}, \mathtt{b}, \mathtt{B}, \mathtt{z}, \mathtt{Z}, \mathtt{l}, \mathtt{L}, \mathtt{0}, \mathtt{1}, \mathtt{r}, \mathtt{R}, \mathtt{e}, \mathtt{E}, \mathtt{Q}\}
$$

with seed $\mathtt{s}$ and $H = (h_0, \dots, h_{d-1})$, where for $0 \le i \le d - 1$

- $h_i(\mathtt{s}) = \mathtt{s} \sqcup^{d-1} \mathtt{a} \mathtt{a} \mathtt{b} \sqcup^{d-1} \mathtt{z} \sqcup^{d-2} \mathtt{l} \mathtt{r} \sqcup^{d-1} \mathtt{e}$ and $h_i(\sqcup) = \sqcup$;
- $h_i(\mathtt{a}) = \mathtt{A} \sqcup^{d-1}$ if $i = d - 1$, and $h_i(\mathtt{a}) = \sqcup^{d}$ otherwise;
- $h_i(\mathtt{b}) = \mathtt{B}$, $h_i(\mathtt{z}) = \mathtt{Z}$, $h_i(\mathtt{l}) = \mathtt{L}$, $h_i(\mathtt{r}) = \mathtt{R}$, $h_i(\mathtt{e}) = \mathtt{E} \circ^{d-i}$ and $h_i(\circ) = \sqcup^{d}$;
- $h_i(\mathtt{A}) = \mathtt{a}^{n_{\psi(i)}} \sqcup$ and $h_i(\mathtt{B}) = \mathtt{a}^{i n_{\psi(i)} / d}\, \mathtt{b}$ if $\psi(i)$ is defined, and $h_i(\mathtt{A}) = h_i(\mathtt{B}) = \mathtt{Q}$ otherwise;
- $h_i(\mathtt{Z}) = \mathtt{z} \sqcup^{d-1}$ if $3$ or $5$ divides $i$, and $h_i(\mathtt{Z}) = \mathtt{z}$ otherwise;
- $h_i(\mathtt{R}) = \mathtt{0} \mathtt{r}$ if $3$ divides $i$, $h_i(\mathtt{R}) = \mathtt{1} \mathtt{r}$ if $5$ divides $i$ and $3$ does not, and $h_i(\mathtt{R}) = \mathtt{r}$ otherwise;
- $h_i(\mathtt{L}) = \mathtt{l}$, $h_i(\mathtt{E}) = \mathtt{e}$, $h_i(\mathtt{0}) = \mathtt{0}$, $h_i(\mathtt{1}) = \mathtt{1}$ and $h_i(\mathtt{Q}) = \mathtt{Q}$.

All these morphisms are non-erasing.

**Lemma (Endrullis and Hendriks).** If $F$ [computes an infinite word](words-computed-by-fractran-programs.md) $W_F$, then $\mathcal{H}_F$ generates an infinite word $H^\omega(\mathtt{s})$ in which $W_F$, read as a word over $\{\mathtt{0}, \mathtt{1}\}$, is prefix embedded.

## Depends on

- [Periodically iterated morphisms (PD0L systems)](periodically-iterated-morphisms-pd0l-systems.md)
- [Fractran programs](../../../computability/generalized-collatz-problem/fractran-programs.md)
- [Words computed by Fractran programs](words-computed-by-fractran-programs.md)

## Proof depends on

None.

## Sources

- J. Endrullis and D. Hendriks, "On periodically iterated morphisms", in *Proceedings of the Joint Meeting of the 23rd EACSL Annual Conference on Computer Science Logic and the 29th Annual ACM/IEEE Symposium on Logic in Computer Science (CSL-LICS 2014)*, ACM, 2014, pp. 1–10, doi:10.1145/2603088.2603152; read in arXiv:1207.2336v1: Definition 4.1 (p. 16), Definition 4.3 (pp. 17–18) and Lemma 4.8 (pp. 21–22), with Lemma 4.7 (pp. 20–21) and $\psi$ from Definition 2.1 (p. 10), in the numbering of that version.
