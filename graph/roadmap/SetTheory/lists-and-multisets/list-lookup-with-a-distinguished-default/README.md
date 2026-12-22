# List lookup with a distinguished default

For a type with a chosen default element, lookup in a list at a natural index returns the entry there if the index is valid, and otherwise returns that default.

## Idea

Unlike optional lookup, this always returns an element; the value alone cannot distinguish an out-of-range index from an entry equal to the default.

## Statements

- [List lookup with a distinguished default (`List.getI`)](list-lookup-with-a-distinguished-default.md).
