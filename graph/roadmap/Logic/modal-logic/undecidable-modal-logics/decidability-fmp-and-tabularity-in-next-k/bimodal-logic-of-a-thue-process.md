# The bimodal logic of a Thue process

Let $A = \{w, b\}$ be an alphabet of two letters and $A^*$ the set of finite words over $A$, the empty word $\epsilon$ included, with concatenation written $u \cdot v$. A *Thue process* over $A$ is a finite set $\mathfrak T$ of equations $u \approx v$ with $u, v \in A^*$, that is, a finite [monoid presentation](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md) over $A$.

Formulas are those of the [normal polymodal logics](../completeness-undecidability/normal-polymodal-logic.md) in a signature of two boxes, written $\Box$ for the letter $w$ and $\blacksquare$ for the letter $b$, over the propositional variables $p_0, p_1, \dots$; their duals are $\Diamond\varphi = \neg\Box\neg\varphi$ and $\blacklozenge\varphi = \neg\blacksquare\neg\varphi$, and $\top = \neg\bot$. For a word $u \in A^*$ and a formula $\varphi$, the formulas $[u]\varphi$ and $\langle u\rangle\varphi$ are defined by recursion on $u$:

$$
[\epsilon]\varphi = \langle\epsilon\rangle\varphi = \varphi, \quad [w]\varphi = \Box\varphi, \quad \langle w\rangle\varphi = \Diamond\varphi, \quad [b]\varphi = \blacksquare\varphi, \quad \langle b\rangle\varphi = \blacklozenge\varphi,
$$

$$
[u \cdot v]\varphi = [u]([v]\varphi), \qquad \langle u \cdot v\rangle\varphi = \langle u\rangle(\langle v\rangle\varphi).
$$

An equation $E = (u \approx v)$ is translated into the formula $E^m = \langle u\rangle p_0 \to [v]p_0$. The *bimodal logic of $\mathfrak T$* is the finitely axiomatized normal bimodal logic

$$
\Lambda(\mathfrak T) = \mathbf K_2 \oplus \big(\{\Diamond p_0 \to \Box p_0,\ \blacklozenge p_0 \to \blacksquare p_0,\ \Diamond\top,\ \blacklozenge\top\} \cup \{E^m : E \in \mathfrak T\}\big),
$$

where $\mathbf K_2 \oplus \Sigma$ is the least normal bimodal logic containing $\Sigma$. The first two axioms make $\Lambda(\mathfrak T)$ an extension of the [fusion](../completeness-undecidability/fusion-of-normal-modal-logics.md) $\mathbf{K.Alt}_1 \otimes \mathbf{K.Alt}_1$ of two copies of $\mathbf{K.Alt}_1 = \mathbf K \oplus (\Diamond p_0 \to \Box p_0)$, one for $\Box$ and one for $\blacksquare$.

## Remarks

The source states: "an alphabet $A$, $A^*$ denotes the set of finite strings over $A$, a member of which we denote by vector arrow, e. g. $\vec u$. The empty string is denoted by $\epsilon$ the concatenation of $\vec u$ and $\vec v$ by $\vec u \cdot \vec v$. A Thue–process is a finite set of equations $\vec v \approx \vec w$, where $\vec v, \vec w \in A^*$. A Thue–process $\mathfrak T$ can be viewed as a finite presentation of a (finitely generated) semigroup." (Kracht and Wolter, p. 40).

The source states: "With a Thue–process over $\{w, b\}$ we associate a modal logic as follows. A word is translated as a sequence of modalities." with the table "$[\epsilon]P := P$, $\langle\epsilon\rangle P := P$, $[b]P := \blacksquare P$, $\langle b\rangle P := \blacklozenge P$, $[w]P := \Box P$, $\langle w\rangle P := \Diamond P$, $[\vec u \cdot \vec v]P := [\vec u]([\vec v]P)$, $\langle\vec u \cdot \vec v\rangle P := \langle\vec u\rangle(\langle\vec v\rangle P)$", and "We translate an equation $E = \vec x \approx \vec y$ by the axiom $E^m := \langle\vec x\rangle p. \to .[\vec y]p$" (p. 40). It continues: "Then with $\mathfrak T$ we associate two logics $\Sigma(\mathfrak T) := \mathbf{K.Alt}_1 \otimes \mathbf{K.Alt}_1 \oplus \{E^m | E \in \mathfrak T\}$, $\Lambda(\mathfrak T) := \Sigma(\mathfrak T) \oplus \Diamond\top \oplus \blacklozenge\top$" (p. 41), and "$\mathbf{alt}_1$ can be axiomatized by $\Diamond p \to \Box p$" (p. 41).

The source states: "This axiom is first–order and says that for every point $s$ every successor $t$ related by an $\vec x$–path from $s$ and every successor $u$ related by a $\vec y$–path from $s$ we have $t = u$. Here, an $\vec x$–path is a path formed by $\vec x$ under the identification of $b$ (= black) with $\blacktriangleleft$ and of $w$ (= white) with $\triangleleft$." (p. 41), and, for the fusion: "Denote by $\Lambda \otimes \Theta$ the bimodal logic whose first operator satisfies the postulates of $\Lambda$ and whose second operator satisfies the postulates of $\Theta$. This is called the independent join or fusion of $\Lambda$ and $\Theta$." (p. 39).

The page adds the reading of a Thue process as a finite monoid presentation, writes the source's variable $p$ as $p_0$, and unfolds $\mathbf{K.Alt}_1 \otimes \mathbf{K.Alt}_1 \oplus \dots$ into one axiomatization over $\mathbf K_2$.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Fusion of normal modal logics](../completeness-undecidability/fusion-of-normal-modal-logics.md)
- [Semigroup presentations and the word problem](../../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/semigroup-presentations-and-the-word-problem.md)

## Proof depends on

None.

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §11, p. 39 (fusion), and §12, pp. 40–41 (Thue processes, the translation of words and equations, and the logics $\Sigma(\mathfrak T)$ and $\Lambda(\mathfrak T)$).
