# The complement class of a decision complexity class

Let $\mathcal C$ be a class of decision problems on finite bitstrings. For a language $L$, write $\overline L = \{0,1\}^* \setminus L$. Its complement reverses the answer on each input string. The complement class $\mathrm{co}\mathcal C$ consists of the languages $L$ for which $\overline L$ belongs to $\mathcal C$.

## Depends on

- [Decision problems](../../complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Language of a decision problem](../../complexity-classes/time-and-space-complexity-classes/lang-of.md)
- [Complexity classes](../../complexity-classes/the-classes-p-np-and-conp/decision-complexity-class.md)

## Proof depends on

None (definition).

## Sources

- Chandan Saha and Abhijat Sharma, [*Computational Complexity Theory*, lecture 7](https://www.csa.iisc.ac.in/~chandan/courses/complexity14/notes/lec7.pdf), August 27, 2014, §1: the paragraph before Definition 1 takes complements in $\{0,1\}^*$, and the note after Definition 3 defines $\mathrm{co}\mathcal C$ for every class $\mathcal C$.
- Sanjeev Arora and Boaz Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of January 8, 2007, §2.6.1, immediately before Definition 2.21: the complement of a binary language.
