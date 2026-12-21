# Unique-completion decoder

Given a check matrix with $h$ rows over a finite field and
$n$ received symbols or erasures, test its kernel words against every visible symbol. Return
the unique matching word, or `none` when there is no such word or there are several.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.7(2)–(4), pp. 129–130 (completion decoder).
