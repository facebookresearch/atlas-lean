# Bounded front buffer for a terminal-first grammar

Let $G$ be a context-free grammar over a finite alphabet $\Sigma$ with start variable $S$. Suppose every production has the form $A\to a\alpha$, where $a\in\Sigma$ and $\alpha$ is a word of variables of length at most $b$, for a fixed integer $b\ge 1$. The tail $\alpha$ may be empty. Let $V$ consist of $S$ and the variables occurring in the productions.

Initially the pending word is $S$. On reading $a$, a production $A\to a\alpha$ updates the pending word $A\gamma$ to $\alpha\gamma$ for any $\gamma\in V^*$.

A machine with finite control and one stack can represent every nonempty pending word as

$$
F C_1\cdots C_k,\qquad k\ge 0,\qquad 1\le |F|\le b,\qquad 1\le |C_i|\le b\quad(1\le i\le k).
$$

The control holds the front block $F$. The ordinary stack symbols are the nonempty words over $V$ of length at most $b$. The stack holds $C_1,\dots,C_k$ from top to bottom above a bottom marker $\bot$. Initially the front is $S$ and the stack is just $\bot$. The empty pending word is represented by a separate state with no outgoing transitions, paired with the stack $\bot$.

From any representation of a nonempty pending word, each applicable production can be simulated in one transition consuming its leading terminal, and every transition realizes such an update. A transition pushes one block, leaves the stack untouched, or performs a pop. Only a pop may inspect the top. It moves an ordinary top block into the control, removing it from the stack. At $\bot$ it reads the marker without removing it and enters the state for the empty word. The input letter alone need not determine the operation.

## Depends on

- [Context-free languages](../../context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md): grammars and their finite sets of productions.
- [Greibach normal form](../../context-free-grammars-and-parsing/greibach-normal-form/is-greibach-normal-form.md): the case with no empty production.
- [Visibly pushdown automata and visibly pushdown languages](visibly-pushdown-automata.md): the stack operations only, without the partition of the alphabet.

## Sources

The buffer construction is derived here. The following references are for context only.

- R. Alur and P. Madhusudan, *Visibly pushdown languages*, STOC 2004, full version of 22 August 2005, §2.1, Definition 1 and the proof of Proposition 1, pp. 4–5 (stack operations and the normal form used for the embedding) (not read; unverified).
- R. Alur and P. Madhusudan, *Adding nesting structure to words*, Journal of the ACM 56(3), 2009, §5.1, proof of Theorem 5.2, pp. 26–27 of the author version (the normal form is assumed without a separate proof) (not read; unverified).
