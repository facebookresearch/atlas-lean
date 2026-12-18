# Weak, weak-strong, and generalized universal register machines

Weak, strong, and weak-strong universality classify deterministic register machines according to whether input and output numbers are encoded by computable maps, while generalized register machines absorb consecutive increment commands into conditional decrement instructions to measure instruction complexity compactly.

Let $M = (m, B, l_0, l_h, P)$ be a deterministic register machine with $m \ge 1$ nonnegative integer registers, instruction-label set $B$, start label $l_0 \in B$, and halt label $l_h \in B$. For each $n \le m$, let $\Phi_M^n : \mathbb{N}^n \rightharpoonup \mathbb{N}$ denote the $n$-ary partial function computed by starting $M$ at label $l_0$ with $(x_1, \dots, x_n)$ in the first $n$ registers and $0$ in all remaining registers, and returning the contents of the first register upon reaching $l_h : \mathrm{HALT}$ (undefined if $M$ does not halt). Fix an admissible enumeration $\Psi$ of register machines computing all unary partial recursive functions, with $M_x$ described by $\Psi(x)$ and $\varphi_x := \Phi_{M_x}^1$ for $x \in \mathbb{N}$.

**Definition (Alhazov–Freund, following Korec 1996 (not read; unverified)).**

1. *Weakly universal register machine:* A register machine $M_u$ is *weakly universal* if there exist computable functions $f, g, h : \mathbb{N} \to \mathbb{N}$ such that for all $x, y \in \mathbb{N}$,

    $$
    \varphi_x(y) = f\bigl(\Phi_{M_u}^2(g(x), h(y))\bigr)
    $$

    (Kleene equality).
2. *Strongly universal register machine:* A register machine $M_u$ is *strongly universal* if there exists a computable function $g : \mathbb{N} \to \mathbb{N}$ such that for all $x, y \in \mathbb{N}$,

    $$
    \varphi_x(y) = \Phi_{M_u}^2(g(x), y).
    $$

3. *Weakly-strongly universal register machine:* A register machine $M_u$ is *weakly-strongly universal* (called $2$-universal in Korec 1996 (not read; unverified)) if there exist recursive functions $g, h : \mathbb{N} \to \mathbb{N}$ such that for all $x, y \in \mathbb{N}$,

    $$
    \varphi_x(y) = \Phi_{M_u}^2(g(x), h(y))
    $$

    (encoded input, unencoded output).
4. *Generalized register machine:* A *generalized register machine* is a deterministic register machine whose non-halting instructions are *generalized $\mathrm{SUB}$-instructions* of the form

    $$
    j : (\mathrm{SUB}(r), A_-(j) k, A_0(j) \ell),
    $$

    where $j \in B \setminus \{l_h\}$, $k, \ell \in B$, $r$ is a register index, and $A_-(j), A_0(j)$ are (possibly empty) finite strings of increment sub-instructions $\mathrm{ADD}(j')$. Executing $j$ decrements register $r$, executes the increments in $A_-(j)$, and jumps to $k$ if register $r$ is nonzero; otherwise it leaves register $r$ at $0$, executes the increments in $A_0(j)$, and jumps to $\ell$. The halt instruction is $l_h : \mathrm{HALT}$.

## Remarks

The source's claims beyond the statement above. Alhazov and Freund (2015, Section 2.2, p. 230) note, citing Minsky (1967) (not read; unverified), that the minimum number of registers is $3$ for strongly universal register machines and $2$ for weakly universal register machines. In Section 3.1 (pp. 234–236), they observe that any standard register machine without unbounded consecutive $\mathrm{ADD}$-chains converts into a generalized register machine, and present Korec's strongly universal $U_{22}$ with $13$ generalized $\mathrm{SUB}$-instructions ($8$ registers) and weakly universal $U_{20}$ with $12$ generalized $\mathrm{SUB}$-instructions ($7$ registers). In Section 3.2 (pp. 236–238), the prime-exponent two-register and two-working-register reductions depart from the separate-input, first-register-output convention of $\Phi_M^2$ above by placing a single joint prime-exponent input encoding in register $1$ (with remaining registers initialized to $0$) and reading the output from register $2$ (for weak $2$-register universality) or from an increment-only register $3$ (for weak-strong universality).

## Depends on

- [Korec's register machine model and program-size measures](korec-register-machine-model-and-size-measures.md)

## Sources

- A. Alhazov and R. Freund, "Variants of Small Universal P Systems with Catalysts", *Fundamenta Informaticae* 138(1–2):227–250, 2015, [doi:10.3233/FI-2015-1209](https://doi.org/10.3233/FI-2015-1209); read in the institutional repository copy ([PDF](https://ibn.idsi.md/sites/default/files/imag_file/alhazov2015.pdf)): Section 2.2 (pp. 229–231, Definitions 2.1, 2.2, and 2.3) and Section 3.1 (pp. 234–236, generalized register machines).
