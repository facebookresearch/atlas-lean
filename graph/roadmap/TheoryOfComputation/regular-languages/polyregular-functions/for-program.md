# For-program

A for-program is a program with nested loops over the positions of its input word that computes a string function; the first-order definable ones, whose Boolean variables are only ever set to true, give the first-order polyregular functions.

A *for-program* over an input alphabet $\Sigma$ and an output alphabet $\Gamma$ reads an input word $w \in \Sigma^*$ and writes an output word in $\Gamma^*$. It is built from the following constructions.

1. *Position variables*, which range over the positions of the input word. They cannot be declared or written to: each is implicitly declared by a for-loop, and its only updates are the iterations that loop performs.
2. *For-loops* `for x in first..last` and `for x in last..first`, in which a position variable `x` iterates over all positions of the input word in increasing, respectively decreasing, order.
3. *If-statements* whose conditions depend on the order and the labels of position variables, such as `y≥x` or `a(y)`, and on Boolean variables, as in `if P and a(x)`.
4. *Output instructions* `output a` for a letter $a \in \Gamma$. The output word is the sequence of letters written, in the order in which the instructions are executed.
5. *Boolean variables*, which may be declared in the scope of a for-loop. A Boolean variable is false when it is declared, and it is reinitialised to false on each iteration of the loop in whose body it is declared; it can be tested and assigned, for example `P := not P`, also from inner loops, which do not reinitialise it.

A for-program is *first-order definable* when the only update allowed for a Boolean variable is `P := true`, that is, a Boolean variable can only change from its initial value false to true.

**Variants.** A for-program can also take an input word together with distinguished positions, represented by free position variables, and produce a Boolean value taken from a distinguished Boolean variable instead of an output word.

## Remarks

The source's claims beyond the statement above. Bojańczyk, Kiefer and Lhote (Section 3, Figure 1) explain for-programs on three programs. Figure 1a, for the function of Example 3 of the source:

    for x in first..last
      for y in last..first
        if y≤x and a(y) then
          output a
        if y≤x and b(y) then
          output b

which writes the concatenation of all reversed prefixes of its input over $\{a, b\}$, so that it maps $abbb$ to $a\,ba\,bba\,bbba$. Figure 1b, in which the Boolean variable `P` is declared in the loop over `x`, is reinitialised to false on each of its iterations and is flipped by the inner loop once for each position `y ≥ x`:

    for x in first..last
      var P : Bool
      for y in last..first
        if y≥x then
          P := not P
      if P and a(x) then
        output a
      if P and b(x) then
        output b

which outputs exactly those letters of the input that are at even distance from the last position. Figure 1c, a first-order definable program with the free variables `x1` and `x2` that sets `P` to true exactly when the input has an `a` between the positions `x1` and `x2`:

    for y in first..last
      if x1≤y and y≤x2 and a(y)
        P := true

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk, S. Kiefer and N. Lhote, "String-to-string interpretations with polynomial-size output", ICALP 2019, LIPIcs 132, 106:1–106:14, [doi:10.4230/LIPIcs.ICALP.2019.106](https://doi.org/10.4230/LIPIcs.ICALP.2019.106): Section 3, the description of the constructions (1)–(5) and Figure 1 (the programs in Figures 1a and 1b, and the program of Figure 1c with its use of free variables and a distinguished Boolean variable), and the definition of first-order definable for-programs. The source explains the formalism on these examples and refers to M. Bojańczyk, "Polyregular functions" (arXiv:1810.08760), for a more detailed description.
