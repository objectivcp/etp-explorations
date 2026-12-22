# Open order-3 implications

Do laws P1, …, Pk together imply a law r? The ETP decided this for a single law as premise. This page is about premises of several laws, for the laws of order at most 3. What is known comes from two sources: an exploration of these laws by attribute exploration, a method of formal concept analysis that goes through the candidate implications in a fixed order and settles each with provers and model finders, and the topic [Conjunctions of rules with three or fewer operations](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations) of the ETP Zulip, started by Pace Nielsen in June 2026, as of 22 December 2026.

Together they leave 2,018 implications with a single law as conclusion open (1,010 up to duality), with 104 different premises (53 up to duality). **All of them hold in every finite magma**, so a countermodel has to be infinite. Infinite countermodels to the 37 implications listed first below would refute all of them.

## Laws and premises

The laws are numbered and written as in the ETP. There are 149, one from each of the 146 ETP classes of laws of order at most 3, except that three classes contain the duals of their laws but no law equal to its own dual; for these, a law and its dual are both included (E14 and E29, E66 and E281, E332 and E387). E212 and E215 stand for the classes of E160 and E161, the representatives used in the Zulip topic.

The proved implications are the ETP's implications between two laws and the implications the exploration proved, with their duals (`data/order3/implications.json`). The closure of a set of laws is the set of the 149 laws that follow from it by the proved implications. A premise is shown minimal, with no law that follows from the others. ∧ joins laws that hold together. The dual of an open implication is open too; one of each pair is listed.

## The 37 weakest open implications

A magma that satisfies A and violates r also refutes B ⇒ s whenever the closure of A contains B and A with s gives r. So countermodels to the weakest open implications refute the others. For each of these 37, an infinite magma satisfying the premise and violating the conclusion would be enough: together, with their opposites, they would decide every implication between these laws. If one of them holds instead, implications with smaller premises may stay open.

1. E48: `x = x ◇ (x ◇ (x ◇ y))` ∧ E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E102: `x = x ◇ ((x ◇ y) ◇ y)` (premise 1)
2. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` ⇒ E359: `x ◇ x = (x ◇ x) ◇ x` (premise 3)
3. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E359: `x ◇ x = (x ◇ x) ◇ x` ⇒ E39: `x ◇ x = y ◇ x` (premise 4)
4. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E48: `x = x ◇ (x ◇ (x ◇ y))` (premise 5)
5. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E4: `x = x ◇ y` (premise 6)
6. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E53: `x = x ◇ (y ◇ (x ◇ y))` (premise 7)
7. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E73: `x = y ◇ (y ◇ (x ◇ y))` ⇒ E26: `x = (x ◇ y) ◇ y` (premise 8)
8. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E5: `x = y ◇ x` (premise 9)
9. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E26: `x = (x ◇ y) ◇ y` (premise 10)
10. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E43: `x ◇ y = y ◇ x` (premise 12)
11. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E326: `x ◇ y = x ◇ (y ◇ y)` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ⇒ E16: `x = y ◇ (y ◇ x)` (premise 13)
12. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E375: `x ◇ y = (x ◇ x) ◇ y` (premise 16)
13. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ⇒ E2: `x = y` (premise 17)
14. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4: `x = x ◇ y` (premise 18)
15. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E159: `x = (x ◇ y) ◇ (y ◇ x)` (premise 19)
16. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E105: `x = x ◇ ((y ◇ x) ◇ y)` (premise 20)
17. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E4: `x = x ◇ y` (premise 22)
18. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E325: `x ◇ y = x ◇ (y ◇ x)` ⇒ E4: `x = x ◇ y` (premise 23)
19. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E280: `x = ((y ◇ y) ◇ x) ◇ x` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y` (premise 25)
20. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y` (premise 26)
21. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y` (premise 27)
22. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` ⇒ E159: `x = (x ◇ y) ◇ (y ◇ x)` (premise 28)
23. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E10: `x = x ◇ (y ◇ x)` (premise 29)
24. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E206: `x = (x ◇ (x ◇ y)) ◇ y` (premise 30)
25. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E326: `x ◇ y = x ◇ (y ◇ y)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E221: `x = (y ◇ (x ◇ y)) ◇ x` (premise 31)
26. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E375: `x ◇ y = (x ◇ x) ◇ y` (premise 33)
27. E50: `x = x ◇ (x ◇ (y ◇ y))` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118: `x = y ◇ ((x ◇ y) ◇ y)` (premise 36)
28. E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E2: `x = y` (premise 37)
29. E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E271: `x = ((y ◇ x) ◇ x) ◇ y` ⇒ E43: `x ◇ y = y ◇ x` (premise 38)
30. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E255: `x = ((x ◇ x) ◇ x) ◇ x` (premise 41)
31. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E107: `x = x ◇ ((y ◇ y) ◇ x)` ⇒ E203: `x = (x ◇ (x ◇ x)) ◇ x` (premise 43)
32. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E203: `x = (x ◇ (x ◇ x)) ◇ x` (premise 45)
33. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E56: `x = x ◇ (y ◇ (y ◇ y))` (premise 46)
34. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E99: `x = x ◇ ((x ◇ x) ◇ x)` (premise 48)
35. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (premise 49)
36. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E211: `x = (x ◇ (y ◇ y)) ◇ x` ⇒ E255: `x = ((x ◇ x) ◇ x) ◇ x` (premise 51)
37. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (premise 52)

## The 53 open premises

Each premise with an open law, up to duality. The conclusion is an irredundant set of its open laws, one that with the premise implies all of them; the number of open laws follows, and *weakest* names the conclusions of the list above. [`order3_open_implications.md`](order3_open_implications.md) gives all the open laws of each premise, numbered as here, and [`order3_open_implications.json`](order3_open_implications.json) all of them as data.

The 24 entries marked † are the relative canonical basis of what is open: with the proved implications, they and their duals imply every open implication. A proof of all of them would also finish the problem. Refuting one of them can leave implications with larger premises open, and with some of the entries proved and others refuted, implications between them can stay open.

The headings are laws from which the ETP refuted some implications with an infinite magma built for the law: the Asterix construction for E65, greedy constructions for E118 and E124, and constructions written by hand for E63 and E73 (`Asterix.lean`, `Generated/Greedy` and `ManuallyProved` in the ETP). A premise is under the first heading whose laws its closure contains; a note names the laws of the headings in its closure that it does not show.


### Premise implies E65 (Asterix), or its dual E261

1. E48: `x = x ◇ (x ◇ (x ◇ y))` ∧ E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E102: `x = x ◇ ((x ◇ y) ◇ y)` (1 open law; weakest: E102)
2. † E48: `x = x ◇ (x ◇ (x ◇ y))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E102: `x = x ◇ ((x ◇ y) ◇ y)` (1 open law)
3. † E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` ⇒ E39: `x ◇ x = y ◇ x` (17 open laws; weakest: E359)
4. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E359: `x ◇ x = (x ◇ x) ◇ x` ⇒ E39: `x ◇ x = y ◇ x` (16 open laws; weakest: E39)
5. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E48: `x = x ◇ (x ◇ (x ◇ y))` (1 open law; weakest: E48)
6. † E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E4: `x = x ◇ y` (61 open laws; weakest: E4)
7. † E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E53: `x = x ◇ (y ◇ (x ◇ y))` (1 open law; weakest: E53)
8. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E73: `x = y ◇ (y ◇ (x ◇ y))` ⇒ E26: `x = (x ◇ y) ◇ y` (11 open laws; weakest: E26)
9. † E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E5: `x = y ◇ x` (61 open laws; weakest: E5)
10. † E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E26: `x = (x ◇ y) ◇ y` (11 open laws; weakest: E26)
11. † E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E228: `x = (y ◇ (y ◇ x)) ◇ x` ⇒ E270: `x = ((y ◇ x) ◇ x) ◇ x` (1 open law)
12. † E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` (self-dual) ⇒ E43: `x ◇ y = y ◇ x` (9 open laws; weakest: E43)
13. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E326: `x ◇ y = x ◇ (y ◇ y)` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ⇒ E16: `x = y ◇ (y ◇ x)` (8 open laws; weakest: E16)
14. † E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ⇒ E55: `x = x ◇ (y ◇ (y ◇ x))` (2 open laws)
15. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E55: `x = x ◇ (y ◇ (y ◇ x))` (2 open laws)
16. † E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E375: `x ◇ y = (x ◇ x) ◇ y` (1 open law; weakest: E375)

### Premise implies E118, E124 (greedy constructions), or their duals E206, E229

17. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ⇒ E2: `x = y` (134 open laws; weakest: E2)
18. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4: `x = x ◇ y` (60 open laws; weakest: E4)
19. † E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4: `x = x ◇ y` (61 open laws; weakest: E159)
20. † E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4: `x = x ◇ y` (61 open laws; weakest: E105)
21. † E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E53: `x = x ◇ (y ◇ (x ◇ y))` (1 open law)
22. † E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E4: `x = x ◇ y` (61 open laws; weakest: E4)
23. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E325: `x ◇ y = x ◇ (y ◇ x)` ⇒ E4: `x = x ◇ y` (61 open laws; weakest: E4)
24. † E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y` (2 open laws)
25. † E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E280: `x = ((y ◇ y) ◇ x) ◇ x` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y` (2 open laws; weakest: E222)
26. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y` (2 open laws; weakest: E222)
27. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E222: `x = (y ◇ (x ◇ y)) ◇ y` (2 open laws; weakest: E222)
28. † E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` ⇒ E10: `x = x ◇ (y ◇ x)` (23 open laws; weakest: E159)
29. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E10: `x = x ◇ (y ◇ x)` (22 open laws; weakest: E10)
30. † E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E206: `x = (x ◇ (x ◇ y)) ◇ y` (1 open law; weakest: E206)
31. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E326: `x ◇ y = x ◇ (y ◇ y)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E5: `x = y ◇ x` (62 open laws; weakest: E221)
32. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E10: `x = x ◇ (y ◇ x)` (22 open laws)
33. † E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E10: `x = x ◇ (y ◇ x)` (23 open laws; weakest: E375)

### Premise implies E63, E73 (constructed by hand), or their duals E271, E274

34. E47: `x = x ◇ (x ◇ (x ◇ x))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118: `x = y ◇ ((x ◇ y) ◇ y)` (2 open laws)
35. E47: `x = x ◇ (x ◇ (x ◇ x))` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118: `x = y ◇ ((x ◇ y) ◇ y)` (2 open laws)
36. E50: `x = x ◇ (x ◇ (y ◇ y))` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118: `x = y ◇ ((x ◇ y) ◇ y)` (2 open laws; weakest: E118)
37. † E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E2: `x = y` (134 open laws; weakest: E2)
38. † E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E271: `x = ((y ◇ x) ◇ x) ◇ y` (self-dual) ⇒ E43: `x ◇ y = y ◇ x` (9 open laws; weakest: E43)
39. † E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (4 open laws)
40. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (4 open laws)
41. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (3 open laws; weakest: E255)
42. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (3 open laws)
43. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E107: `x = x ◇ ((y ◇ y) ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (6 open laws; weakest: E203)
44. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (8 open laws)
45. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (6 open laws; weakest: E203)
46. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (7 open laws; weakest: E56)
47. † E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (5 open laws)
48. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (4 open laws; weakest: E99)
49. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (3 open laws; weakest: E125)
50. † E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (4 open laws)
51. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E211: `x = (x ◇ (y ◇ y)) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (4 open laws; weakest: E255)
52. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (2 open laws; weakest: E125)
53. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E125: `x = y ◇ ((y ◇ x) ◇ y)` (2 open laws)

## Why they hold in finite magmas

With the proved implications, 25 implications that hold in all finite magmas give every open implication, up to duality. Vampire proved 24 of them from the premise and the statement that each left and each right multiplication is injective if and only if it is surjective; 2 of these also needed it for a multiplication restricted to its own image. The problems are in `data/order3/finite`. The other one is E65 ∧ E385 ⇒ E375, whose dual, E261 ∧ E325 ⇒ E326, was [proved in Lean by Aristotle](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/616667033), by induction on powers of the right multiplications; the equational steps of that proof are in `data/order3/finite/65_385__375_dual`, checked again with Vampire. The topic had settled the finite case before; these proofs are an independent check.

## What was tried

For 22 of the 24 entries marked †, each law of the conclusion, with the premise closed under the proved implications: Vampire `--mode casc` 1 h, the E prover `--auto-schedule` 30 min and Vampire `--schedule casc_sat` 30 min, one core each. Knuth–Bendix completion of all the open premises, with the Knuth–Bendix order and two lexicographic path orders, 600 s each, completed none.

## The two computations compared

- **Classes.** The 3,867 classes of conjunctions that Pace Nielsen [computed](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/607431148) are exactly the 3,867 sets of laws closed under the proved implications here, computed independently.
- **Open implications.** The exploration had left 2,870 open, with 155 premises (80 up to duality), each of them one of those classes. 22 of the magmas posted in the topic refute 852 of them and settle 51 premises. The topic [finished the finite case](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/631132092) on 13 October 2026.
- **Consistency.** None of the 93 tables posted in the topic violates a proved implication.

The magmas used, each checked here by brute force on all 149 laws. The posts say how they were found, many of them with Mace4, ChatGPT, Aristotle or Claude.

| Magma | Size | Posted by | Refutes, for example |
|---|---|---|---|
| Z1 | 12 | [Bernhard Reinke, 2026-06-22](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/605618132) | E49 ∧ E260 ⇒ E10 |
| Z2 | 19 | [Bruno Le Floch, 2026-06-16](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/603879928) | E212 ∧ E281 ∧ E283 ⇒ E73 |
| Z3 | 21 | [Bernhard Reinke, 2026-06-18](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/604533262) | E75 ∧ E212 ⇒ E99 |
| Z4 | 22 | [Bernhard Reinke, 2026-06-22](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/605759093) | E101 ∧ E206 ⇒ E4 |
| Z5 | 22 | [Pace Nielsen, 2026-08-17](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/617030672) | E55 ∧ E105 ∧ E159 ∧ E209 ⇒ E26 |
| Z6 | 24 | [Pace Nielsen, 2026-08-17](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/617009313) | E55 ∧ E102 ∧ E159 ∧ E209 ⇒ E26 |
| Z7 | 27 | [Pace Nielsen, 2026-06-12](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/602605207) | E118 ∧ E229 ∧ E283 ⇒ E66 |
| Z8 | 27 | [Pace Nielsen, 2026-06-12](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/602605207) | E50 ∧ E63 ∧ E75 ⇒ E53 |
| Z9 | 32 | [Pace Nielsen, 2026-08-18](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/617083787) | E102 ∧ E105 ∧ E159 ∧ E209 ⇒ E26 |
| Z10 | 32 | [Pace Nielsen, 2026-08-10](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/615685400) | E53 ∧ E55 ∧ E261 ⇒ E159 |
| Z11 | 48 | [Bernhard Reinke, 2026-06-16](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/603786089) | E117 ∧ E159 ∧ E221 ∧ E228 ∧ E263 ⇒ E16 |
| Z12 | 64 | [Pace Nielsen, 2026-08-21](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/617833988) | E75 ∧ E118 ∧ E280 ⇒ E43 |
| Z13 | 64 | [Pace Nielsen, 2026-06-12](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/602605207) | E56 ∧ E63 ⇒ E26 |
| Z14 | 120 | [Pace Nielsen, 2026-06-16](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/603852424) | E55 ∧ E102 ∧ E325 ⇒ E105 |
| Z15 | 120 | [Pace Nielsen, 2026-06-16](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/603857234) | E102 ∧ E105 ∧ E325 ⇒ E55 |
| Z16 | 243 | [Bernhard Reinke, 2026-06-13](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/602887186) | E212 ∧ E229 ∧ E283 ⇒ E264 |
| Z17 | 243 | [Bernhard Reinke, 2026-06-13](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/602801212) | E50 ∧ E63 ⇒ E26 |
| Z18 | 337 | [Pace Nielsen, 2026-09-14](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/624071931) | E75 ∧ E118 ∧ E375 ⇒ E43 |
| Z19 | 1,345 | [Pace Nielsen, 2026-09-08](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/622410401) | E75 ∧ E261 ⇒ E209 |
| Z20 | 4,345 | [Pace Nielsen, 2026-09-11](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/623302780) | E105 ∧ E167 ⇒ E127 |
| Z21 | 4,801 | [Pace Nielsen, 2026-10-13](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/631132092) | E75 ∧ E167 ∧ E209 ⇒ E2 |
| Z22 | 5,209 | [Pace Nielsen, 2026-09-02](https://leanprover.zulipchat.com/#narrow/channel/458659-Equational/topic/Conjunctions.20of.20rules.20with.20three.20or.20fewer.20operations/near/621104953) | E75 ∧ E209 ∧ E264 ⇒ E2 |

Z18, Z19, Z20, Z21 and Z22 are built and checked by `data/order3/large_magmas.py`. The template of 24 points in the construction of size 1,345 was not in the post; the one used here was found by a search of our own.

## Number of theories

A theory here is a set of these laws that is exactly the set of the 149 laws some magma satisfies. Of the 3,867 closed sets, 3,763 are known to be theories: every law outside the set fails in a known magma satisfying the set. The other 104 are the closures of the open premises, so the number of theories is between 3,763 and 3,867. For finite magmas the number is exactly 3,755: see [The finite case](../README.md#the-finite-case).

## Lean

The proved implications and the finite magmas given as tables are checked in Lean, in the library `Order3`. Not in Lean are the 5 magmas of `data/order3/large_magmas.py`; the finite proofs above; the refutations by the free magma over a premise, which is infinite, certified instead by a convergent rewrite system for the premise (`data/order3/free_magmas.json`); and those taken from the ETP's own refutations.

If you settle one of these implications, please open an issue at https://github.com/objectivcp/etp-explorations/issues.
