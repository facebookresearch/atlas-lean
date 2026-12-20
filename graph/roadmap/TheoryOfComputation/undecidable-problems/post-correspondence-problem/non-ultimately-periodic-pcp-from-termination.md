# Undecidable termination with n rules makes non-ultimately periodic infinite solutions undecidable for size n + 3

If some semi-Thue system with $n$ rules has an undecidable termination problem, then no algorithm decides, for instances of the Post correspondence problem with $n + 3$ letters in their domain alphabet, whether they have an infinite solution that is not ultimately periodic.

An *instance of size $m$* is a pair $(h, g)$ of morphisms $h, g : A^* \to B^*$ of free monoids, where $A$ is an alphabet of $m$ letters and $B$ is a finite alphabet; it is given by $B$ and the $2m$ words $h(a)$ and $g(a)$ for $a \in A$, and instances are identified with natural numbers through a computable coding. An *infinite solution* of $(h, g)$ is an infinite word $\omega \in A^\omega$ such that $h(u)$ and $g(u)$ are comparable, one a prefix of the other, for every finite prefix $u$ of $\omega$, as in [the infinite Post correspondence problem](the-infinite-post-correspondence-problem.md). An infinite word $\omega = \omega_0 \omega_1 \omega_2 \cdots$, read as the sequence $i \mapsto \omega_i$, is *ultimately periodic* when it is [eventually periodic](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md): there are natural numbers $p > 0$ and $i_0$ with $\omega_{i+p} = \omega_i$ for every $i \ge i_0$.

**Theorem (Halava and Harju).** Let $n$ be a natural number, and suppose that some semi-Thue system with $n$ rules has an undecidable [termination problem](../string-rewriting-systems/termination-on-a-word.md): with its words identified with natural numbers through a computable coding, the set of words on which it terminates is not [decidable](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md). Then the set of instances of size $n + 3$ that have an infinite solution that is not ultimately periodic is not decidable.

## Remarks

The source states: "Lemma 1. If the termination problem is undecidable for n-rule semi–Thue system, then it is undecidable for instances of the PCP size n + 3 whether or not there exists an infinite solution that is not ultimately periodic." (p. 554). It defines the size of an instance as "the cardinality $|A|$ of its domain alphabet $A$" (p. 551), and ultimately periodic words by "An infinite word $\omega \in A^\omega$ is called ultimately periodic, if it can be written in the form $\omega = uv^\omega$ for some finite words $u$ and $v$." (p. 552), where $v^\omega$ stands for $\{v\}^\omega$, the set of infinite concatenations of words of a set $K \subseteq A^+$ of nonempty words (p. 552). By [a finite prefix followed by a repeating block](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic-iff-exists-append.md), these are exactly the eventually periodic infinite words of the statement.

## Depends on

- [The infinite Post correspondence problem](the-infinite-post-correspondence-problem.md)
- [Ultimately periodic sequences](../../../Dynamics/topological-symbolic-dynamics/eventually-periodic-sequences/is-ultimately-periodic.md)
- [Termination of a semi-Thue system on a word](../string-rewriting-systems/termination-on-a-word.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The proof of the source's Lemma 1 (pp. 553–555) modifies a construction of Claus. A full expansion adds or links a page for each step below.

**Setup** (Section 3, pp. 553–554).

- *The system.* The coding $\varphi(a_k) = ab^ka$ of an alphabet $\{a_1, \ldots, a_m\}$ keeps the number of rules and undecidable termination (p. 553; quoted on [A three-rule semi-Thue system has an undecidable termination problem](../string-rewriting-systems/three-rule-semi-thue-undecidable-termination.md)). So $T = (\{a, b\}, R)$ may be taken binary, with rules $t_i = (u_i, v_i)$, $i = 1, \ldots, n$, where $u_i, v_i \in (abb^*a)^*$, and $R = \{t_1, \ldots, t_n\}$ also serves as an alphabet of $n$ letters. No rule of $T$ has an empty left side: a rule $(\varepsilon, y)$ applies to every word, so a system with one terminates on no word, and its termination problem is decidable.
- *The marker and the desynchronizing morphisms.* The word $f = aa$ is a marker, not a letter; it is not an image of $\varphi$ (p. 554). For the letter $d$, the morphisms $\ell_d, r_d : \{a, b\}^* \to \{a, b, d\}^*$ are given by $\ell_d(x) = dx$ and $r_d(x) = xd$ for $x \in \{a, b\}$, so that $\ell_d(w)\,d = d\,r_d(w)$ for every word $w$ (p. 553).
- *The instance.* For an input word $u \in (abb^*a)^*$, the coding $u = \varphi(w)$ of an input word $w$ of the original system, the instance $(h, g)$ has domain $\{a, b, d\} \cup R$, with $n + 3$ letters, and target alphabet $\{a, b, d\}$:
  $h(x) = \ell_d(x)$ and $g(x) = r_d(x)$ for $x \in \{a, b\}$; $h(t_i) = \ell_d(v_i)$ and $g(t_i) = r_d(u_i)$ for $t_i \in R$; $h(d) = \ell_d(uf)$ and $g(d) = d$ (p. 554).
  It is Claus's instance without its letter $e$, which ends a finite solution: "Define the instance $(h, g)$ as above except that the letter $e$ is omitted, i.e., $h, g : (\{a, b, d\} \cup R)^* \to \{a, b, d\}^*$." (p. 554). The map $u \mapsto (h, g)$ is computable. The coded system terminates on $\varphi(w)$ exactly when the original system terminates on $w$, since a coded left side occurs in a coded word only as a run of whole blocks $ab^ka$; so termination stays undecidable on coded inputs.
- *Trivial solutions.* "For decision problems concerning infinite solutions, the construction of Claus is not directly useful. Indeed, the instances defined above have trivial infinite solutions, for example, $d(uf)^\omega$ is always an infinite solution." (p. 554). The instance without $e$ has the same solution, so only solutions that are not ultimately periodic carry information about $T$.

**Steps of the proof** (pp. 554–555). For a word $\beta$ over $\{a, b, d\} \cup R$, write $\beta^-$ and $\beta^+$ for the words obtained by replacing each rule letter $t_i$ by $u_i$ and by $v_i$. Write $\to_T^*$ for the reflexive-transitive closure of $\to_T$, as in [Derivations in a string rewriting system](../string-rewriting-systems/derives.md).

1. *The form of the infinite solutions.* If no rule of $T$ has an empty left side or an empty right side, and the input word $u$ is coded, every infinite solution has the form $\omega = d\,\beta_1 f \beta_2 f \cdots$. Here each block $\beta_i = x_{i0}\,t_{i1}\,x_{i1} \cdots t_{ip_i}\,x_{ip_i}$ has $p_i \ge 0$ rule letters $t_{ij}$ and words $x_{ij}$ without rule letters, and $\beta_1^- = u$, $\beta_i^- \to_T^* \beta_i^+ = \beta_{i+1}^-$ for each $i$; the source writes the blocks as $w_i$ and the last condition as $w_i \to_T^* w_{i+1}$.
    - The source asserts this without proof: "Then, necessarily $\omega = dw_1 f w_2 f \cdots$, where each $w_i$ is as in (1)." (p. 555).
    - For Claus's finite solutions it refers to Claus and to Harju and Karhumäki: "It can be proved, see e.g. [2] or [7], that the solutions (if exist) of $(h, g)$ are necessarily of the form $dw_1 f w_2 f \cdots f w_m e$" (p. 554). Its references [2] and [7] are V. Claus, "Some remarks on PCP(k) and related problems", *Bulletin of the EATCS* 12 (1980), pp. 54–61, and T. Harju and J. Karhumäki, "Morphisms", in *Handbook of Formal Languages*, volume 1, Springer, 1997, pp. 439–510.
    - A good expansion adds a planned page for this form, from a source that proves it, under these hypotheses: every left side $u_i$ and every right side $v_i$ is nonempty, so that every $g(t_i)$ and every $h(t_i)$ is nonempty, and $u$ is coded. Without the last two, the form fails (see *Rules with an empty right side* and *Uncoded input words* below).
2. *From an infinite derivation to a solution that is not ultimately periodic.* Let $u = w_1 \to_T w_2 \to_T \cdots$ be an infinite derivation, with $w_j = x_ju_{i_j}y_j$ and $w_{j+1} = x_jv_{i_j}y_j$.
    - Since $h(x_jt_{i_j}y_j) = \ell_d(w_{j+1})$ and $g(x_jt_{i_j}y_j) = r_d(w_j)$, the word $d\,x_1t_{i_1}y_1\,f\,x_2t_{i_2}y_2\,f \cdots$ is an infinite solution.
    - Since $h(w) = \ell_d(w)$ and $g(w) = r_d(w)$ for words $w$ over $\{a, b\}$, inserting $j$ copies of the block $w_jf$ before the $j$-th step also gives an infinite solution, $d\,(w_1f)\,x_1t_{i_1}y_1\,f\,(w_2f)^2\,x_2t_{i_2}y_2\,f\,(w_3f)^3 \cdots$.
    - It is not ultimately periodic, since the gaps between its rule letters grow without bound (pp. 554–555).
3. *From a solution that is not ultimately periodic to an infinite derivation.* Under the hypotheses of step 1, every infinite solution has the form given there. In such a solution that is not ultimately periodic, infinitely many blocks contain a rule letter. If only finitely many did, the blocks would be equal from some point on, and $\omega$ would be ultimately periodic. Each block with a rule letter contributes at least one step to $u = \beta_1^- \to_T^* \beta_2^- \to_T^* \cdots$, so this is an infinite derivation of $T$ from $u$ (p. 555). The source writes the set of these blocks as $\{i \mid p_i > 1\}$; its argument uses the blocks with $p_i \ge 1$.
4. *Size.* The domain has $n + 3$ letters and $u \mapsto (h, g)$ is computable, so a decision procedure for instances of size $n + 3$ would decide whether $T$ terminates on coded inputs $u$.

**Rules with an empty right side.** The source's proof of Lemma 1 does not treat them, and steps 1 and 3 fail for them.

- If $v_i = \varepsilon$, then $h(t_i) = \ell_d(\varepsilon)$ is the empty word.
- With two such rules $t_i$ and $t_j$, the word $t_i\,t_j\,t_i^2\,t_j\,t_i^3\,t_j \cdots$ is an infinite solution for every input word $u$, since $h$ maps each of its prefixes to the empty word. It is not ultimately periodic and contains no letter $d$, so the instance is a yes-instance whether or not $T$ terminates on $u$.
- With one such rule, $t_i^\omega$ is an infinite solution, ultimately periodic but not of the form in step 1.
- Unlike an empty left side, an empty right side is not excluded by undecidable termination.
- The source's Lemma 2, for its size-$(n + 6)$ construction, handles the case: "In the special case, where $v_i = \varepsilon$, we define $h(t_i) = d$." (p. 556).

A full expansion therefore also adds either a source or an argument that the $n$-rule system can be taken with no rule whose right side is empty, keeping $n$ rules and undecidable termination, or a modified instance for such rules, with its proof.

**Uncoded input words.** The source takes "the input word" without restriction (p. 554), and for an uncoded input the form of step 1 fails even when every side is nonempty.

- Take the single coded rule $t_1 = (aba, aba)$ and $u = ab$, so that $uf = abaa$ and $h(d) = \ell_d(abaa)$.
- The blocks $t_1a$ and $abaa$ both have images $\ell_d(abaa)$ under $h$ and $r_d(abaa)$ under $g$, so $d$ followed by any infinite sequence of these two blocks is an infinite solution.
- A sequence that starts with $t_1a$ and is not ultimately periodic gives a solution that is not ultimately periodic, although $T$ terminates on $ab$.

The reduction needs only coded inputs, on which termination is still undecidable (see *The instance* above), so step 1 and the page for its form take $u$ coded.

## Sources

- V. Halava and T. Harju, "Undecidability of infinite Post correspondence problem for instances of size 9", *RAIRO – Theoretical Informatics and Applications* 40(4):551–557, 2006, doi:10.1051/ita:2006039: Section 1, pp. 551–552 (instances, their size, infinite solutions and ultimately periodic words), and Section 3, Lemma 1 and its proof, pp. 553–555, with the construction of Claus it modifies, pp. 553–554. Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2006039.pdf (the published version).
