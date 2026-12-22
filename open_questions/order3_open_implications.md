# All open order-3 implications

Every open implication with a single law as conclusion between the 149 laws of order at most 3 of [`order3.md`](order3.md), for premises closed under the proved implications (defined there): 2,018 in all, 1,010 up to duality, with 104 different closed premises, 53 up to duality. An implication P ⇒ r is open exactly when the closure of P is listed here with r among its open laws, or the dual closure with the dual of r. All of them hold in every finite magma.

Each closed premise is listed once up to duality, numbered as in [`order3.md`](order3.md): a minimal premise, then ⇒ and its open laws, given by number. For the dual premise, the open laws are the duals of those listed. A premise whose closure is its own dual is marked self-dual; its open laws are duals of each other in pairs, and both are listed, so the 53 entries list 1,018 open laws. Where x = y (E2) is open, every law outside the closure is open; for these 2 entries the closure is given instead. The laws are listed at the end, each with its dual.

This list only shrinks as implications are decided. A countermodel removes each law it violates from each premise it satisfies. A proof of A ⇒ r adds r, and whatever then follows by the proved implications, to the closure of each premise whose closure contains A.

[`order3_open_implications.json`](order3_open_implications.json) lists all the closed premises: for each, `premise` is a minimal premise, `closure` its closure, `open` its open laws, and `dual` the position, counting from 0, of the dual premise in the list.


## Premise implies E65 (Asterix), or its dual E261

1. E48: `x = x ◇ (x ◇ (x ◇ y))` ∧ E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E102
2. E48: `x = x ◇ (x ◇ (x ◇ y))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E102
3. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` ⇒ E39, E52, E55, E58, E62, E72, E75, E359, E361, E364, E367, E370, E375, E378, E381, E385, E395
4. E49: `x = x ◇ (x ◇ (y ◇ x))` ∧ E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E359: `x ◇ x = (x ◇ x) ◇ x` ⇒ E39, E52, E55, E58, E62, E72, E75, E361, E364, E367, E370, E375, E378, E381, E385, E395
5. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E102: `x = x ◇ ((x ◇ y) ◇ y)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E48
6. E53: `x = x ◇ (y ◇ (x ◇ y))` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E55, E56, E58, E100, E101, E102, E103, E104, E105, E106, E107, E108, E109, E111, E152, E153, E156, E159, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
7. E55: `x = x ◇ (y ◇ (y ◇ x))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` ⇒ E53
8. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E73: `x = y ◇ (y ◇ (x ◇ y))` ⇒ E26, E102, E117, E125, E167, E212, E229, E258, E263, E335, E362
9. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E5, E10, E13, E16, E25, E28, E31, E39, E49, E52, E55, E58, E62, E72, E75, E101, E104, E107, E117, E127, E138, E153, E156, E162, E166, E205, E208, E211, E218, E221, E224, E228, E231, E238, E242, E246, E257, E260, E263, E266, E270, E273, E280, E283, E309, E312, E315, E318, E323, E329, E333, E336, E343, E361, E364, E367, E370, E378, E381, E385, E395
10. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E26, E73, E102, E117, E125, E212, E229, E258, E263, E335, E362
11. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E228: `x = (y ◇ (y ◇ x)) ◇ x` ⇒ E270
12. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E261: `x = ((x ◇ y) ◇ x) ◇ y` (self-dual) ⇒ E43, E63, E117, E124, E206, E209, E271, E332, E387
13. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E326: `x ◇ y = x ◇ (y ◇ y)` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ⇒ E16, E55, E72, E127, E208, E228, E315, E333
14. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ⇒ E55, E72
15. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E364: `x ◇ x = (y ◇ x) ◇ x` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E55, E72
16. E65: `x = y ◇ (x ◇ (y ◇ x))` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E375

## Premise implies E118, E124 (greedy constructions), or their duals E206, E229

17. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E124: `x = y ◇ ((y ◇ x) ◇ x)` ⇒ E2 and so every law outside the closure, 134 laws; the closure is E1, E3, E8, E23, E47, E73, E99, E124, E151, E203, E255, E307, E326, E359, E375
18. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E102, E103, E104, E106, E107, E108, E109, E111, E152, E153, E156, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
19. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E102, E103, E104, E106, E107, E108, E109, E111, E152, E153, E156, E159, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
20. E101: `x = x ◇ ((x ◇ y) ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E102, E103, E104, E105, E106, E107, E108, E109, E111, E152, E153, E156, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
21. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ⇒ E53
22. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E209: `x = (x ◇ (y ◇ x)) ◇ y` ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E101, E102, E103, E104, E106, E107, E108, E109, E111, E152, E153, E156, E159, E162, E205, E208, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E325, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
23. E105: `x = x ◇ ((y ◇ x) ◇ y)` ∧ E206: `x = (x ◇ (x ◇ y)) ◇ y` ∧ E325: `x ◇ y = x ◇ (y ◇ x)` ⇒ E4, E9, E10, E11, E24, E25, E26, E38, E48, E49, E50, E52, E53, E55, E56, E58, E100, E101, E102, E103, E104, E106, E107, E108, E109, E111, E152, E153, E156, E159, E162, E205, E208, E209, E211, E212, E215, E256, E257, E258, E260, E261, E263, E264, E266, E308, E309, E310, E311, E323, E327, E329, E360, E361, E362, E363, E374, E377, E378, E379, E381
24. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E222, E274
25. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E280: `x = ((y ◇ y) ◇ x) ◇ x` ⇒ E222, E274
26. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E222, E274
27. E118: `x = y ◇ ((x ◇ y) ◇ y)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E222, E274
28. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` ⇒ E10, E13, E16, E39, E101, E104, E107, E117, E127, E138, E156, E159, E162, E166, E361, E364, E367, E370, E375, E378, E381, E385, E395
29. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E153: `x = (x ◇ x) ◇ (y ◇ x)` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E10, E13, E16, E39, E101, E104, E107, E117, E127, E138, E156, E162, E166, E361, E364, E367, E370, E375, E378, E381, E385, E395
30. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E206
31. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E326: `x ◇ y = x ◇ (y ◇ y)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E5, E10, E13, E16, E25, E28, E31, E39, E49, E52, E55, E58, E62, E65, E72, E75, E101, E104, E107, E117, E127, E138, E153, E156, E159, E162, E166, E205, E208, E211, E218, E221, E224, E228, E231, E238, E242, E246, E257, E260, E263, E266, E270, E273, E280, E283, E309, E312, E315, E318, E323, E329, E333, E336, E343, E361, E364, E367, E370, E378, E381, E395
32. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E10, E13, E16, E39, E101, E104, E107, E117, E127, E138, E153, E156, E159, E162, E166, E361, E364, E367, E370, E378, E381, E395
33. E124: `x = y ◇ ((y ◇ x) ◇ x)` ∧ E385: `x ◇ y = (y ◇ x) ◇ y` ⇒ E10, E13, E16, E39, E101, E104, E107, E117, E127, E138, E153, E156, E159, E162, E166, E361, E364, E367, E370, E375, E378, E381, E395

## Premise implies E63, E73 (constructed by hand), or their duals E271, E274

34. E47: `x = x ◇ (x ◇ (x ◇ x))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118, E222
35. E47: `x = x ◇ (x ◇ (x ◇ x))` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118, E222
36. E50: `x = x ◇ (x ◇ (y ◇ y))` ∧ E274: `x = ((y ◇ x) ◇ y) ◇ y` ⇒ E118, E222
37. E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E167: `x = (y ◇ x) ◇ (x ◇ y)` ⇒ E2 and so every law outside the closure, 134 laws; the closure is E1, E3, E8, E23, E47, E63, E99, E151, E167, E203, E255, E307, E326, E359, E375
38. E63: `x = y ◇ (x ◇ (x ◇ y))` ∧ E271: `x = ((y ◇ x) ◇ x) ◇ y` (self-dual) ⇒ E43, E65, E117, E124, E206, E209, E261, E332, E387
39. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ⇒ E125, E203, E229, E255
40. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E125, E203, E229, E255
41. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125, E229, E255
42. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E99: `x = x ◇ ((x ◇ x) ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E125, E229, E255
43. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E107: `x = x ◇ ((y ◇ y) ◇ x)` ⇒ E125, E203, E211, E229, E255, E280
44. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ⇒ E56, E125, E151, E203, E229, E231, E255, E283
45. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E125, E203, E229, E231, E255, E283
46. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E108: `x = x ◇ ((y ◇ y) ◇ y)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E56, E125, E151, E229, E231, E255, E283
47. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ⇒ E99, E125, E203, E229, E255
48. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E151: `x = (x ◇ x) ◇ (x ◇ x)` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E99, E125, E229, E255
49. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E159: `x = (x ◇ y) ◇ (y ◇ x)` ⇒ E125, E229, E271
50. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E203: `x = (x ◇ (x ◇ x)) ◇ x` ⇒ E99, E125, E229, E255
51. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E211: `x = (x ◇ (y ◇ y)) ◇ x` ⇒ E125, E229, E255, E280
52. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E283: `x = ((y ◇ y) ◇ y) ◇ x` ⇒ E125, E229
53. E73: `x = y ◇ (y ◇ (x ◇ y))` ∧ E375: `x ◇ y = (x ◇ x) ◇ y` ⇒ E125, E229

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
