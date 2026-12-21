# Dropping a prefix satisfying a test

Dropping the initial run of entries satisfying a Boolean predicate leaves an empty list exactly when every entry in the original list passes the predicate.

## Idea

One failure stops the scan: it leaves that entry and everything after it in the result.

## Statements

- [Dropping a prefix satisfying a test (`List.dropWhile_eq_nil_iff`)](dropping-a-prefix-satisfying-a-test.md).
