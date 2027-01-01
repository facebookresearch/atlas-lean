# 3-PARTITION with unary input is NP-complete

3-PARTITION remains NP-complete when the numbers are written in unary, not just when they are written in binary.

The input is a list of $3m$ nonnegative integers $k_1,\ldots,k_{3m}$, with $m\ge 1$, and a target nonnegative integer $s$, written in unary with delimiters. For an input whose sum is $ms$, decide whether the list of indices can be partitioned into $m$ triples with sum $s$ in each triple. A list of the wrong length or total is rejected. Equivalently on the valid inputs, $s$ can be inferred from the total divided by $m$.

## Depends on

- [Feasible 3-partition instances](three-partition-feasible.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

None.

## Proof outline

A certificate assigns each index to a group; the sizes and sums can be checked in polynomial time. Strong NP-hardness for the classical 3-PARTITION restriction, with positive entries between $s/4$ and $s/2$, means it remains NP-hard on instances with polynomially bounded numbers. Writing those numbers in unary takes polynomial time. These instances are also valid in the nonnegative formulation above, with the same answer. NP-hardness of the unrestricted binary encoding alone would not imply this result.

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman, 1979, §4.2 and problem SP15 (strong NP-completeness of 3-PARTITION).
- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Problem 3, p. 18:5 (the unary nonnegative formulation).
