# All open order-3 implications

Every open implication with a single law as conclusion between the 149 laws of order at most 3 of [`order3.md`](order3.md), for premises closed under the proved implications (defined there): 2,870 in all, 1,436 up to duality, with 155 different closed premises, 80 up to duality. An implication P ⇒ r is open exactly when the closure of P is listed here with r among its open laws, or the dual closure with the dual of r. So deciding these implications would decide every implication between these laws.

Each closed premise is listed once up to duality: a minimal premise, one with no law that follows from the others, then ⇒ and its open laws, given by number. Each of them is a separate open implication, from the premise to that law. For the dual premise, the open laws are the duals of those listed. A premise whose closure is its own dual is marked self-dual; its open laws are duals of each other in pairs, and both are listed, so the 80 entries list 1,459 open laws. Where x = y (E2) is open, every law outside the closure is open, with any mark of E2; for these 4 entries the closure is given instead. Entries are numbered on this page; (question N) marks the premise of question N of [`order3.md`](order3.md). With the proved implications, those questions imply every implication here. The headings, the notes after the entries and the marks **24** and **100** are as there. The laws are listed at the end, numbered and written as in the ETP, each with its dual among them.

This list only shrinks as implications are decided. A countermodel removes each law it violates from each premise it satisfies. A proof of A ⇒ r adds r, and whatever then follows by the proved implications, to the closure of each premise whose closure contains A, and these laws are no longer open under it. Premises may merge as their closures grow, but no open implication is ever added.

[`order3_open_implications.json`](order3_open_implications.json) lists all the closed premises: for each, `premise` is a minimal premise, `closure` its closure, `open` its open laws, and `dual` the position, counting from 0, of the dual premise in the list. The proved implications and the finite magmas are checked in Lean, in the library `Order3` of etp-explorations. Two kinds of refutations are not: those by the free magma over a premise, which is infinite, certified instead by a convergent rewrite system for the premise (`data/order3/free_magmas.json` of etp-explorations), and those taken from the ETP's own refutations.


## Premise implies E65 (Asterix), or its dual E261

1. E48: `x = x ◇ (x ◇ (x ◇ y))` ∧ E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E102
2. E48: `x = x ◇ (x ◇ (x ◇ y))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` (question 1) ⇒ E102
3. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` (question 2) ⇒ E39 **100**, E52 **24**, E55 **24**, E58 **24**, E62 **24**, E72 **24**, E75 **24**, E359, E361 **24**, E364 **24**, E367 **24**, E370 **24**, E375 **24**, E378 **24**, E381 **24**, E385 **24**, E395 **24**
4. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E359: `x ◇ x = (x ◇ x) ◇ x` ⇒ E39 **100**, E52, E55, E58, E62, E72, E75, E361, E364, E367, E370, E375, E378, E381, E385, E395
5. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` (question 3) ⇒ E159
6. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E48 **100**
7. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` (question 4) ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E55, E56, E58, E100, E101, E102, E103, E104, E105, E106, E107, E108, E109, E111, E152, E153, E156, E159, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
8. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` (question 5) ⇒ E53
9. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E73: `x = y ◇ (y ◇ (x ◇ y))` ⇒ E26 **100**, E102 **24**, E117 **24**, E125 **24**, E167 **24**, E212 **24**, E229 **24**, E258 **24**, E263 **24**, E335 **24**, E362 **24**
10. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` (question 6) ⇒ E5 **24**, E10 **24**, E13 **24**, E16 **24**, E25 **24**, E28 **24**, E31 **24**, E39 **24**, E49 **24**, E52 **24**, E55 **24**, E58 **24**, E62 **24**, E72 **24**, E75 **24**, E101 **24**, E104 **24**, E107 **24**, E117 **24**, E127 **24**, E138 **24**, E153 **24**, E156 **24**, E162 **24**, E166 **24**, E205 **24**, E208 **24**, E211 **24**, E218 **24**, E221 **24**, E224 **24**, E228 **24**, E231 **24**, E238 **24**, E242 **24**, E246 **24**, E257 **24**, E260 **24**, E263 **24**, E266 **24**, E270 **24**, E273 **24**, E280 **24**, E283 **24**, E309 **24**, E312 **24**, E315 **24**, E318 **24**, E323 **24**, E329 **24**, E333 **24**, E336 **24**, E343 **24**, E361 **24**, E364 **24**, E367 **24**, E370 **24**, E378 **24**, E381 **24**, E385 **24**, E395 **24**
11. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` (question 7) ⇒ E26, E73, E102, E117, E125, E212, E229, E258, E263, E335, E362
12. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E228: `x = (y ◇ (y ◇ x)) ◇ x` (question 8) ⇒ E270 **24**
13. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` (question 9) ⇒ E43, E63, E117, E124, E206, E209, E271, E332, E387 (self-dual)
14. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E264: `x = ((x ◇ y) ◇ y) ◇ y` (question 10) ⇒ E117
15. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E326: `x ◇ y = x ◇ (y ◇ y)` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ⇒ E16 **100**, E55 **24**, E72 **24**, E127 **24**, E208 **24**, E228 **24**, E315 **24**, E333 **24**
16. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` (question 11) ⇒ E55, E72
17. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E55, E72
18. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` (question 12) ⇒ E375 **24**

## Premise implies E118, E124 (greedy constructions), or their duals E229, E206

19. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ⇒ E2 and so every law outside the closure, 134 laws; the closure is E1, E3, E8, E23, E47, E73, E99, E124, E151, E203, E255, E307, E326, E359, E375
20. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E280: `x = ((y ◇ y) ◇ x) ◇ x` (question 13) ⇒ E43, E73, E125, E229, E264 (premise also implies E274)
21. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E127 (premise also implies E274)
22. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` (question 14) ⇒ E43, E73, E125, E229, E264, E332, E387 (premise also implies E274)
23. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4 **100**, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E102, E103, E104, E106, E107, E108, E109, E111, E152, E153, E156, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
24. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E102, E103, E104, E106, E107, E108, E109, E111, E152, E153, E156, E159, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
25. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4 **100**, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E102, E103, E104, E105, E106, E107, E108, E109, E111, E152, E153, E156, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
26. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` (question 15) ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E102, E103, E104, E105, E106, E107, E108, E109, E111, E152, E153, E156, E159, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
27. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` (question 16) ⇒ E53
28. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` (question 17) ⇒ E4 **24**, E9 **24**, E10 **24**, E11 **24**, E24 **24**, E25 **24**, E26 **24**, E38 **24**, E48 **24**, E49 **24**, E50 **24**, E52 **24**, E53 **24**, E55 **24**, E56 **24**, E58 **24**, E100 **24**, E101 **24**, E102 **24**, E103 **24**, E104 **24**, E106 **24**, E107 **24**, E108 **24**, E109 **24**, E111 **24**, E152 **24**, E153 **24**, E156 **24**, E159 **24**, E162 **24**, E205 **24**, E208 **24**, E211 **24**, E212 **24**, E215 **24**, E256 **24**, E257 **24**, E258 **24**, E260 **24**, E261 **24**, E263 **24**, E264 **24**, E266 **24**, E308 **24**, E309 **24**, E310 **24**, E311 **24**, E323 **24**, E325 **24**, E327 **24**, E329 **24**, E360 **24**, E361 **24**, E362 **24**, E363 **24**, E374 **24**, E377 **24**, E378 **24**, E379 **24**, E381 **24**
29. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E325: `x ◇ y = x ◇ (y ◇ x)` ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E101, E102, E103, E104, E106, E107, E108, E109, E111, E152, E153, E156, E159, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
30. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` (question 18) ⇒ E222, E274
31. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E280: `x = ((y ◇ y) ◇ x) ◇ x` (question 19) ⇒ E222 **100**, E274
32. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E75, E127, E222, E274
33. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E222, E274
34. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` (question 20) ⇒ E10 **100**, E13 **24**, E16 **24**, E39 **24**, E101 **24**, E104 **24**, E107 **24**, E117 **24**, E127 **24**, E138 **24**, E156 **24**, E159, E162 **24**, E166 **24**, E361 **24**, E364 **24**, E367 **24**, E370 **24**, E375 **24**, E378 **24**, E381 **24**, E385 **24**, E395 **24**
35. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E10, E13, E16, E39, E101, E104, E107, E117, E127, E138, E156, E162, E166, E361, E364, E367, E370, E375, E378, E381, E385, E395
36. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` (question 21) ⇒ E206
37. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E326: `x ◇ y = x ◇ (y ◇ y)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E5, E10, E13, E16, E25, E28, E31, E39, E49, E52, E55, E58, E62, E65, E72, E75, E101, E104, E107, E117, E127, E138, E153, E156, E159, E162, E166, E205, E208, E211, E218, E221, E224, E228, E231, E238, E242, E246, E257, E260, E263, E266, E270, E273, E280, E283, E309, E312, E315, E318, E323, E329, E333, E336, E343, E361, E364, E367, E370, E378, E381, E395
38. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E10, E13, E16, E39, E101, E104, E107, E117, E127, E138, E153, E156, E159, E162, E166, E361, E364, E367, E370, E378, E381, E395
39. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` (question 22) ⇒ E10, E13, E16, E39, E101, E104, E107, E117, E127, E138, E153, E156, E159, E162, E166, E361, E364, E367, E370, E375, E378, E381, E395
40. E125: `x = y ◇ ((y ◇ x) ◇ y)` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` (question 23) ⇒ E212, E264 (premise implies E73, E229)
41. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E127: `x = y ◇ ((y ◇ y) ◇ x)` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E75 (premise also implies E274)
42. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E229: `x = (y ◇ (y ◇ x)) ◇ y` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E66, E127, E212, E281 (self-dual; premise also implies E73, E274)

## Premise implies E63, E73 (constructed by hand), or their duals E271, E274

43. E47: `x = x ◇ (x ◇ (x ◇ x))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118, E222
44. E47: `x = x ◇ (x ◇ (x ◇ x))` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118, E222
45. E50: `x = x ◇ (x ◇ (y ◇ y))` ∧ E63: `x = y ◇ (x ◇ (x ◇ y))` (question 24) ⇒ E26, E53, E75
46. E50: `x = x ◇ (x ◇ (y ◇ y))` ∧ E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E75: `x = y ◇ (y ◇ (y ◇ x))` ⇒ E53
47. E50: `x = x ◇ (x ◇ (y ◇ y))` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118, E222
48. E56: `x = x ◇ (y ◇ (y ◇ y))` ∧ E63: `x = y ◇ (x ◇ (x ◇ y))` (question 25) ⇒ E26, E75
49. E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` (question 26) ⇒ E2 **24** and so every law outside the closure, 134 laws; the closure is E1, E3, E8, E23, E47, E63, E99, E151, E167, E203, E255, E307, E326, E359, E375
50. E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E271: `x = ((y ◇ x) ◇ x) ◇ y` (question 27) ⇒ E43, E65, E117, E124, E206, E209, E261, E332, E387 (self-dual)
51. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` (question 28) ⇒ E125, E203, E229, E255
52. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E125, E203, E229, E255
53. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125, E229, E255
54. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125, E229, E255
55. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E107: `x = x ◇ ((y ◇ y) ◇ x)` ⇒ E125, E203, E211, E229, E255, E280
56. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ⇒ E56, E125, E151, E203, E212, E229, E231, E255, E264, E283
57. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E125, E203, E212, E229, E231, E255, E264, E283
58. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E56, E125, E151, E212, E229, E231, E255, E264, E283
59. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` (question 29) ⇒ E99, E125, E203, E229, E255
60. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E99, E125, E229, E255
61. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E125, E229, E271
62. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` (question 30) ⇒ E99, E125, E229, E255
63. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E211: `x = (x ◇ (y ◇ y)) ◇ x` ⇒ E125, E229, E255, E280
64. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E125, E212, E229, E264
65. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E125, E229

## Other premises

66. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E260: `x = ((x ◇ y) ◇ x) ◇ x` (question 31) ⇒ E10, E25, E52, E55, E101, E104, E107, E153, E156, E205, E208, E211, E257, E263, E309, E323, E361, E378 (self-dual)
67. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E26, E212, E258, E263, E325, E362
68. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E26, E105, E212, E258, E263, E325, E362
69. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E325: `x ◇ y = x ◇ (y ◇ x)` (question 32) ⇒ E105
70. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E26, E102, E212, E258, E263, E325, E362
71. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` (question 33) ⇒ E26, E102, E105, E212, E258, E263, E325, E362
72. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E117: `x = y ◇ ((x ◇ y) ◇ x)` ∧ E264: `x = ((x ◇ y) ◇ y) ◇ y` ⇒ E2 and so every law outside the closure, 133 laws; the closure is E1, E3, E8, E23, E47, E75, E99, E117, E151, E203, E255, E264, E307, E326, E359, E375
73. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E2 and so every law outside the closure, 133 laws; the closure is E1, E3, E8, E23, E47, E75, E99, E151, E167, E203, E209, E255, E307, E326, E359, E375
74. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` (question 34) ⇒ E261
75. E75: `x = y ◇ (y ◇ (y ◇ x))` ∧ E212: `x = (x ◇ (y ◇ y)) ◇ y` (question 35) ⇒ E99, E255
76. E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E26, E55, E212, E258, E263, E325, E362
77. E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E325: `x ◇ y = x ◇ (y ◇ x)` (question 36) ⇒ E55
78. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` (question 37) ⇒ E26, E55, E102, E212, E258, E263, E325, E362
79. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` (question 38) ⇒ E127
80. E212: `x = (x ◇ (y ◇ y)) ◇ y` ∧ E281: `x = ((y ◇ y) ◇ x) ◇ y` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` (question 39) ⇒ E73, E75, E118, E125, E222, E229, E264, E274 (self-dual)

## Laws

- E1: `x = x` (dual: itself)
- E2: `x = y` (dual: itself)
- E3: `x = x ◇ x` (dual: itself)
- E4: `x = x ◇ y` (dual E5)
- E5: `x = y ◇ x` (dual E4)
- E8: `x = x ◇ (x ◇ x)` (dual E23)
- E9: `x = x ◇ (x ◇ y)` (dual E28)
- E10: `x = x ◇ (y ◇ x)` (dual E25)
- E11: `x = x ◇ (y ◇ y)` (dual E31)
- E13: `x = y ◇ (x ◇ x)` (dual E24)
- E14: `x = y ◇ (x ◇ y)` (dual E29)
- E16: `x = y ◇ (y ◇ x)` (dual E26)
- E23: `x = (x ◇ x) ◇ x` (dual E8)
- E24: `x = (x ◇ x) ◇ y` (dual E13)
- E25: `x = (x ◇ y) ◇ x` (dual E10)
- E26: `x = (x ◇ y) ◇ y` (dual E16)
- E28: `x = (y ◇ x) ◇ x` (dual E9)
- E29: `x = (y ◇ x) ◇ y` (dual E14)
- E31: `x = (y ◇ y) ◇ x` (dual E11)
- E38: `x ◇ x = x ◇ y` (dual E39)
- E39: `x ◇ x = y ◇ x` (dual E38)
- E40: `x ◇ x = y ◇ y` (dual: itself)
- E41: `x ◇ x = y ◇ z` (dual: itself)
- E43: `x ◇ y = y ◇ x` (dual: itself)
- E47: `x = x ◇ (x ◇ (x ◇ x))` (dual E255)
- E48: `x = x ◇ (x ◇ (x ◇ y))` (dual E270)
- E49: `x = x ◇ (x ◇ (y ◇ x))` (dual E260)
- E50: `x = x ◇ (x ◇ (y ◇ y))` (dual E280)
- E52: `x = x ◇ (y ◇ (x ◇ x))` (dual E257)
- E53: `x = x ◇ (y ◇ (x ◇ y))` (dual E273)
- E55: `x = x ◇ (y ◇ (y ◇ x))` (dual E263)
- E56: `x = x ◇ (y ◇ (y ◇ y))` (dual E283)
- E58: `x = x ◇ (y ◇ (z ◇ x))` (dual E266)
- E62: `x = y ◇ (x ◇ (x ◇ x))` (dual E256)
- E63: `x = y ◇ (x ◇ (x ◇ y))` (dual E271)
- E65: `x = y ◇ (x ◇ (y ◇ x))` (dual E261)
- E66: `x = y ◇ (x ◇ (y ◇ y))` (dual E281)
- E72: `x = y ◇ (y ◇ (x ◇ x))` (dual E258)
- E73: `x = y ◇ (y ◇ (x ◇ y))` (dual E274)
- E75: `x = y ◇ (y ◇ (y ◇ x))` (dual E264)
- E99: `x = x ◇ ((x ◇ x) ◇ x)` (dual E203)
- E100: `x = x ◇ ((x ◇ x) ◇ y)` (dual E218)
- E101: `x = x ◇ ((x ◇ y) ◇ x)` (dual E208)
- E102: `x = x ◇ ((x ◇ y) ◇ y)` (dual E228)
- E103: `x = x ◇ ((x ◇ y) ◇ z)` (dual E238)
- E104: `x = x ◇ ((y ◇ x) ◇ x)` (dual E205)
- E105: `x = x ◇ ((y ◇ x) ◇ y)` (dual E221)
- E106: `x = x ◇ ((y ◇ x) ◇ z)` (dual E224)
- E107: `x = x ◇ ((y ◇ y) ◇ x)` (dual E211)
- E108: `x = x ◇ ((y ◇ y) ◇ y)` (dual E231)
- E109: `x = x ◇ ((y ◇ y) ◇ z)` (dual E246)
- E111: `x = x ◇ ((y ◇ z) ◇ y)` (dual E242)
- E115: `x = y ◇ ((x ◇ x) ◇ y)` (dual E219)
- E117: `x = y ◇ ((x ◇ y) ◇ x)` (dual E209)
- E118: `x = y ◇ ((x ◇ y) ◇ y)` (dual E229)
- E124: `x = y ◇ ((y ◇ x) ◇ x)` (dual E206)
- E125: `x = y ◇ ((y ◇ x) ◇ y)` (dual E222)
- E127: `x = y ◇ ((y ◇ y) ◇ x)` (dual E212)
- E138: `x = y ◇ ((z ◇ y) ◇ x)` (dual E215)
- E151: `x = (x ◇ x) ◇ (x ◇ x)` (dual: itself)
- E152: `x = (x ◇ x) ◇ (x ◇ y)` (dual E166)
- E153: `x = (x ◇ x) ◇ (y ◇ x)` (dual E156)
- E156: `x = (x ◇ y) ◇ (x ◇ x)` (dual E153)
- E159: `x = (x ◇ y) ◇ (y ◇ x)` (dual: itself)
- E162: `x = (x ◇ y) ◇ (z ◇ x)` (dual: itself)
- E166: `x = (y ◇ x) ◇ (x ◇ x)` (dual E152)
- E167: `x = (y ◇ x) ◇ (x ◇ y)` (dual: itself)
- E168: `x = (y ◇ x) ◇ (x ◇ z)` (dual: itself)
- E203: `x = (x ◇ (x ◇ x)) ◇ x` (dual E99)
- E205: `x = (x ◇ (x ◇ y)) ◇ x` (dual E104)
- E206: `x = (x ◇ (x ◇ y)) ◇ y` (dual E124)
- E208: `x = (x ◇ (y ◇ x)) ◇ x` (dual E101)
- E209: `x = (x ◇ (y ◇ x)) ◇ y` (dual E117)
- E211: `x = (x ◇ (y ◇ y)) ◇ x` (dual E107)
- E212: `x = (x ◇ (y ◇ y)) ◇ y` (dual E127)
- E215: `x = (x ◇ (y ◇ z)) ◇ y` (dual E138)
- E218: `x = (y ◇ (x ◇ x)) ◇ x` (dual E100)
- E219: `x = (y ◇ (x ◇ x)) ◇ y` (dual E115)
- E221: `x = (y ◇ (x ◇ y)) ◇ x` (dual E105)
- E222: `x = (y ◇ (x ◇ y)) ◇ y` (dual E125)
- E224: `x = (y ◇ (x ◇ z)) ◇ x` (dual E106)
- E228: `x = (y ◇ (y ◇ x)) ◇ x` (dual E102)
- E229: `x = (y ◇ (y ◇ x)) ◇ y` (dual E118)
- E231: `x = (y ◇ (y ◇ y)) ◇ x` (dual E108)
- E238: `x = (y ◇ (z ◇ x)) ◇ x` (dual E103)
- E242: `x = (y ◇ (z ◇ y)) ◇ x` (dual E111)
- E246: `x = (y ◇ (z ◇ z)) ◇ x` (dual E109)
- E255: `x = ((x ◇ x) ◇ x) ◇ x` (dual E47)
- E256: `x = ((x ◇ x) ◇ x) ◇ y` (dual E62)
- E257: `x = ((x ◇ x) ◇ y) ◇ x` (dual E52)
- E258: `x = ((x ◇ x) ◇ y) ◇ y` (dual E72)
- E260: `x = ((x ◇ y) ◇ x) ◇ x` (dual E49)
- E261: `x = ((x ◇ y) ◇ x) ◇ y` (dual E65)
- E263: `x = ((x ◇ y) ◇ y) ◇ x` (dual E55)
- E264: `x = ((x ◇ y) ◇ y) ◇ y` (dual E75)
- E266: `x = ((x ◇ y) ◇ z) ◇ x` (dual E58)
- E270: `x = ((y ◇ x) ◇ x) ◇ x` (dual E48)
- E271: `x = ((y ◇ x) ◇ x) ◇ y` (dual E63)
- E273: `x = ((y ◇ x) ◇ y) ◇ x` (dual E53)
- E274: `x = ((y ◇ x) ◇ y) ◇ y` (dual E73)
- E280: `x = ((y ◇ y) ◇ x) ◇ x` (dual E50)
- E281: `x = ((y ◇ y) ◇ x) ◇ y` (dual E66)
- E283: `x = ((y ◇ y) ◇ y) ◇ x` (dual E56)
- E307: `x ◇ x = x ◇ (x ◇ x)` (dual E359)
- E308: `x ◇ x = x ◇ (x ◇ y)` (dual E364)
- E309: `x ◇ x = x ◇ (y ◇ x)` (dual E361)
- E310: `x ◇ x = x ◇ (y ◇ y)` (dual E367)
- E311: `x ◇ x = x ◇ (y ◇ z)` (dual E370)
- E312: `x ◇ x = y ◇ (x ◇ x)` (dual E360)
- E313: `x ◇ x = y ◇ (x ◇ y)` (dual E365)
- E314: `x ◇ x = y ◇ (x ◇ z)` (dual E366)
- E315: `x ◇ x = y ◇ (y ◇ x)` (dual E362)
- E316: `x ◇ x = y ◇ (y ◇ y)` (dual E368)
- E317: `x ◇ x = y ◇ (y ◇ z)` (dual E372)
- E318: `x ◇ x = y ◇ (z ◇ x)` (dual E363)
- E319: `x ◇ x = y ◇ (z ◇ y)` (dual E371)
- E323: `x ◇ y = x ◇ (x ◇ y)` (dual E378)
- E325: `x ◇ y = x ◇ (y ◇ x)` (dual E385)
- E326: `x ◇ y = x ◇ (y ◇ y)` (dual E375)
- E327: `x ◇ y = x ◇ (y ◇ z)` (dual E395)
- E329: `x ◇ y = x ◇ (z ◇ y)` (dual E381)
- E332: `x ◇ y = y ◇ (x ◇ x)` (dual E387)
- E333: `x ◇ y = y ◇ (x ◇ y)` (dual E377)
- E335: `x ◇ y = y ◇ (y ◇ x)` (dual E384)
- E336: `x ◇ y = y ◇ (y ◇ y)` (dual E374)
- E343: `x ◇ y = z ◇ (x ◇ y)` (dual E379)
- E359: `x ◇ x = (x ◇ x) ◇ x` (dual E307)
- E360: `x ◇ x = (x ◇ x) ◇ y` (dual E312)
- E361: `x ◇ x = (x ◇ y) ◇ x` (dual E309)
- E362: `x ◇ x = (x ◇ y) ◇ y` (dual E315)
- E363: `x ◇ x = (x ◇ y) ◇ z` (dual E318)
- E364: `x ◇ x = (y ◇ x) ◇ x` (dual E308)
- E365: `x ◇ x = (y ◇ x) ◇ y` (dual E313)
- E366: `x ◇ x = (y ◇ x) ◇ z` (dual E314)
- E367: `x ◇ x = (y ◇ y) ◇ x` (dual E310)
- E368: `x ◇ x = (y ◇ y) ◇ y` (dual E316)
- E370: `x ◇ x = (y ◇ z) ◇ x` (dual E311)
- E371: `x ◇ x = (y ◇ z) ◇ y` (dual E319)
- E372: `x ◇ x = (y ◇ z) ◇ z` (dual E317)
- E374: `x ◇ y = (x ◇ x) ◇ x` (dual E336)
- E375: `x ◇ y = (x ◇ x) ◇ y` (dual E326)
- E377: `x ◇ y = (x ◇ y) ◇ x` (dual E333)
- E378: `x ◇ y = (x ◇ y) ◇ y` (dual E323)
- E379: `x ◇ y = (x ◇ y) ◇ z` (dual E343)
- E381: `x ◇ y = (x ◇ z) ◇ y` (dual E329)
- E384: `x ◇ y = (y ◇ x) ◇ x` (dual E335)
- E385: `x ◇ y = (y ◇ x) ◇ y` (dual E325)
- E387: `x ◇ y = (y ◇ y) ◇ x` (dual E332)
- E395: `x ◇ y = (z ◇ x) ◇ y` (dual E327)

