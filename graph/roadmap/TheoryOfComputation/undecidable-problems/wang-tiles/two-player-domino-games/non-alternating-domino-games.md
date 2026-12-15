# Non-alternating domino games and balanced turn orders

In a non-alternating domino game the order in which the two players move is a fixed infinite word over $\{A, B\}$; a
balanced word spreads the moves of $A$ as evenly as possible.

**Definitions.** Let $d > 0$, let $(\mathcal{A}, \mathcal{F})$ be an SFT presentation on $\mathbb{Z}^d$, let $E \subseteq \mathbb{Z}^d$, and
let $s = s_0 s_1 s_2 \cdots \in \{A, B\}^{\mathbb{N}}$ be an infinite word, the *turn order*. The *non-alternating domino game*
$\Gamma_s(\mathcal{A}, \mathcal{F}, E)$ has the moves, final positions and winner of the
[domino game](the-two-player-domino-game.md) $\Gamma(\mathcal{A}, \mathcal{F}, E)$, except that the player who moves at turn $t$
(turns counted from $0$) is $s_t$ instead of the players alternating, so that a position records the pattern and the
remaining turn order $s_t s_{t+1} \cdots$. The alternating game $\Gamma(\mathcal{A}, \mathcal{F}, E)$ is
$\Gamma_s(\mathcal{A}, \mathcal{F}, E)$ for $s = ABAB\cdots$. For a fixed word $s$, the *non-alternating domino game problem*
$\mathrm{nadgame}_s(\mathbb{Z}^d)$ asks, given an SFT presentation $(\mathcal{A}, \mathcal{F})$ on $\mathbb{Z}^d$, whether $A$ has a
winning strategy in $\Gamma_s(\mathcal{A}, \mathcal{F}, \mathbb{Z}^d)$.

Write $|w|_A$ for the number of letters $A$ in a finite word $w$. The word $s$ is *balanced* if
$\bigl| |s_i \cdots s_{i+n}|_A - |s_j \cdots s_{j+n}|_A \bigr| \le 1$ for all $i, j, n \in \mathbb{N}$, that is, if any two factors of
$s$ of the same length contain numbers of $A$ that differ by at most $1$; equivalently, $s$ is a
[balanced infinite word](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/sturmian-words/is-balanced.md)
when $A$ is read as $1$ and $B$ as $0$. The *frequency* of $A$ in $s$ is the limit

$$
f_A(s) = \lim_{n \to \infty} \frac{|s_0 s_1 \cdots s_n|_A}{n+1} \in [0, 1],
$$

when it exists.

## Depends on

- [The two-player domino game](the-two-player-domino-game.md)
- [Balanced infinite words](../../../../Combinatorics/combinatorics-on-words/morphic-sturmian-words/sturmian-words/is-balanced.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Section 5, after Definition 2: "Proposition 5. Let $s$ be a balanced
word. The number $\lim_{n \to \infty} \frac{|s_{0,n}|_A}{n+1} \in [0, 1]$ exists and is called $f_A(s)$, the frequency of $A$ in
$s$." The source gives no proof; it refers to M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University
Press, 2002, Chapter 2, for balanced words.

## Sources

- B. Hellouin de Menibus and R. Pallen, "Two-player domino games", in *Twenty Years of Theoretical and Practical Synergies (CiE 2024)*, Lecture Notes in Computer Science 14773, pp. 139–152, Springer, 2024, doi:[10.1007/978-3-031-64309-5_12](https://doi.org/10.1007/978-3-031-64309-5_12); read in arXiv:2310.19759v2: Section 5 (Non-alternating play), its opening paragraphs, Definition 2 and the definition of $f_A(s)$ in Proposition 5, with the numbering of that version.
