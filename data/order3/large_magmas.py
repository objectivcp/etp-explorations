"""Five finite magmas too large to be given as tables: built from their definitions and checked by brute force.

Each satisfies the laws listed for it, checked on all pairs of elements (all of them have at most two variables),
and violates each of the other laws of order at most 3 in laws.txt, at an assignment found here.

usage: python3 large_magmas.py laws.txt [SIZE ...]    (all sizes by default)
"""
import random
import re
import sys

# --- Sizes 4801 and 5209: x*y = x + r(k)(y - x) mod p, where y - x = g^i and k = i mod len(r); x*x = x. ---
CYCLOTOMIC = {
    4801: (7, [2497, 2521, 743, 4360, 1381, 3940, 702, 39, 514, 1398, 2461, 3419, 1332, 3395, 2192, 2243, 2842, 148,
               1053, 1491, 1405, 1616, 1232, 613, 2925, 3367, 3420, 2460, 1021, 4362, 1107, 228, 2569, 2461, 1962,
               2460, 3421, 2513, 3270, 2719, 4072, 615, 1637, 819, 3674, 2984, 2610, 1856, 1989, 4559, 3238, 179,
               3910, 1915, 3947, 14, 1508, 2461, 4624, 2653, 3087, 2531, 2600, 1912, 4763, 222, 3186, 4002, 2348,
               3022, 2169, 3315, 2942, 2381, 4645, 3657, 2009, 1818, 428, 244, 4278, 148, 840, 1491, 767, 989, 3167,
               3034, 2925, 3650, 1322, 4444, 3298, 1928, 1878, 228, 1515, 3976, 3410, 4772, 2342, 963, 814, 2738,
               2214, 844, 4633, 3101, 3674, 1644, 59, 884, 524, 2195, 3238, 2340, 4035, 1915, 3534, 1768, 2281,
               2670, 4624, 926, 686, 2874, 4760, 44, 3665, 2521, 3738, 2462, 2547, 2734, 3988, 39, 998, 3958, 169,
               3381, 2009, 3395, 4743, 244, 4616, 1009, 1053, 3629, 1405, 2314, 2178, 1614, 1158, 3436, 3420, 2013,
               1021, 85, 42, 3052, 3797, 2421, 1962, 442, 3421, 258, 4100, 3061, 2214, 2461, 2381, 819, 1896, 3073,
               742, 884, 2896, 3793, 3749, 3958, 3397, 3186, 1420, 1929, 2281, 4462, 4624, 2342, 1856, 1056, 878, 44]),
    5209: (17, [4863, 10, 1203, 4517, 1473, 374, 2000, 3639, 1324, 766, 893, 4851, 871, 5026, 2200, 2535, 208, 742,
                4268, 879, 5197, 2609, 5137, 4737]),
}


def cyclotomic(p):
    g, ratios = CYCLOTOMIC[p]
    f, power = [0] * p, 1
    for i in range(p - 1):
        f[power] = ratios[i % len(ratios)] * power % p
        power = power * g % p
    return [[(x + f[(y - x) % p]) % p for y in range(p)] for x in range(p)]


# --- Size 1345 = 8 * 168 + 1: eight copies of the affine plane over F_13 with x*y = 5x + 9y, sharing the point 0.
# The other 168 points of a copy form 56 triples. Two points of different copies are multiplied in the block of
# the transversal design TD(8, 56) through their triples, by a partial product on 8 triples of 3 points. ---
TEMPLATE = [
    [None, None, None, 10, 14, 17, 19, 5, 11, 18, 23, 13, 16, 8, 20, 9, 21, 7, 15, 22, 4, 12, 6, 3],
    [None, None, None, 15, 11, 12, 9, 20, 3, 14, 19, 21, 18, 17, 6, 8, 10, 22, 5, 16, 23, 4, 13, 7],
    [None, None, None, 13, 16, 9, 4, 10, 18, 22, 12, 20, 7, 19, 15, 23, 6, 11, 21, 3, 17, 8, 5, 14],
    [18, 22, 7, None, None, None, 13, 17, 20, 1, 8, 14, 0, 23, 16, 19, 11, 2, 12, 21, 10, 15, 9, 6],
    [8, 19, 23, None, None, None, 18, 14, 15, 12, 2, 6, 17, 1, 21, 0, 20, 9, 11, 13, 22, 7, 16, 10],
    [21, 6, 20, None, None, None, 16, 19, 12, 7, 13, 0, 22, 15, 2, 10, 1, 18, 23, 9, 14, 11, 8, 17],
    [15, 21, 13, 0, 22, 10, None, None, None, 16, 20, 2, 4, 11, 17, 3, 23, 19, 1, 14, 5, 18, 12, 9],
    [14, 16, 22, 11, 1, 23, None, None, None, 0, 17, 18, 15, 5, 9, 20, 4, 21, 3, 2, 12, 10, 19, 13],
    [23, 12, 17, 21, 9, 2, None, None, None, 19, 1, 15, 10, 16, 3, 22, 18, 5, 13, 4, 0, 14, 11, 20],
    [4, 17, 8, 18, 21, 16, 3, 22, 13, None, None, None, 19, 2, 5, 7, 14, 20, 6, 23, 1, 0, 15, 12],
    [6, 5, 15, 17, 19, 22, 14, 4, 23, None, None, None, 3, 20, 0, 18, 8, 12, 2, 7, 21, 13, 1, 16],
    [16, 7, 3, 23, 15, 20, 21, 12, 5, None, None, None, 1, 4, 18, 13, 19, 6, 22, 0, 8, 17, 14, 2],
    [9, 23, 4, 7, 20, 11, 0, 21, 19, 6, 22, 16, None, None, None, 1, 5, 8, 10, 17, 2, 3, 18, 15],
    [5, 10, 21, 9, 8, 18, 20, 1, 22, 17, 7, 23, None, None, None, 6, 2, 3, 0, 11, 15, 16, 4, 19],
    [22, 3, 11, 19, 10, 6, 23, 18, 2, 21, 15, 8, None, None, None, 4, 7, 0, 16, 1, 9, 20, 17, 5],
    [13, 20, 5, 12, 23, 7, 10, 2, 14, 3, 21, 1, 9, 22, 19, None, None, None, 4, 8, 11, 6, 0, 18],
    [3, 14, 18, 8, 13, 21, 12, 11, 0, 2, 4, 22, 20, 10, 23, None, None, None, 9, 5, 6, 19, 7, 1],
    [19, 4, 12, 22, 6, 14, 1, 13, 9, 23, 0, 5, 21, 18, 11, None, None, None, 7, 10, 3, 2, 20, 8],
    [7, 11, 14, 16, 2, 8, 15, 23, 10, 13, 5, 17, 6, 21, 4, 12, 22, 1, None, None, None, 9, 3, 0],
    [12, 8, 9, 6, 17, 0, 11, 16, 21, 15, 14, 3, 5, 7, 22, 2, 13, 23, None, None, None, 1, 10, 4],
    [10, 13, 6, 1, 7, 15, 22, 9, 17, 4, 16, 12, 23, 3, 8, 21, 0, 14, None, None, None, 5, 2, 11],
    [20, 15, 10, 2, 18, 13, 5, 0, 16, 8, 3, 19, 11, 6, 1, 14, 9, 4, 17, 12, 7, None, None, None],
    [11, 18, 16, 14, 0, 19, 17, 3, 1, 20, 6, 4, 2, 9, 7, 5, 12, 10, 8, 15, 13, None, None, None],
    [17, 9, 19, 20, 12, 1, 2, 15, 4, 5, 18, 7, 8, 0, 10, 11, 3, 13, 14, 6, 16, None, None, None],
]


def gf8(a, b):
    r = 0
    for k in range(3):
        if b >> k & 1:
            r ^= a << k
    for k in (4, 3):
        if r >> k & 1:
            r ^= 0b1011 << (k - 3)
    return r


def glued():
    rows8 = [[x, y] + [gf8(m, x) ^ y for m in range(1, 7)] for x in range(8) for y in range(8)]
    rows7 = [[x, y] + [(m * x + y) % 7 for m in range(1, 7)] for x in range(7) for y in range(7)]
    block = {}
    for a in rows8:
        for b in rows7:
            r = [7 * p + q for p, q in zip(a, b)]
            for i in range(8):
                for j in range(8):
                    if i != j:
                        block[i, r[i], j, r[j]] = r

    def product(x, y):
        if x == 0 or y == 0 or (x - 1) // 168 == (y - 1) // 168:
            copy = ((x or y) - 1) // 168 if x or y else 0
            (a, b), (c, d) = divmod((x - 1) % 168 + 1 if x else 0, 13), divmod((y - 1) % 168 + 1 if y else 0, 13)
            w = 13 * ((5 * a + 9 * c) % 13) + (5 * b + 9 * d) % 13
            return 1 + 168 * copy + w - 1 if w else 0
        (i, u), (j, v) = divmod(x - 1, 168), divmod(y - 1, 168)
        k, t = divmod(TEMPLATE[3 * i + u % 3][3 * j + v % 3], 3)
        return 1 + 168 * k + 3 * block[i, u // 3, j, v // 3][k] + t
    return [[product(x, y) for y in range(1345)] for x in range(1345)]


# --- Size 4345 = 1 + 4 * 6 * 181: x*y = D^3(x) + y for a loop on 0 and the triples (p, i, m), p < 181, i < 6, m < 4,
# with D(p, i, m) = (p, i, m + 1), built from Steiner systems S(2,4,181) and S(2,6,181). ---
BASE4 = [[0, 1, 48, 132], [0, 27, 29, 125], [0, 4, 11, 166], [0, 108, 116, 138], [0, 16, 44, 121], [0, 9, 70, 102],
         [0, 64, 122, 176], [0, 36, 46, 99], [0, 75, 126, 161], [0, 3, 34, 144], [0, 101, 119, 142], [0, 12, 33,
         136], [0, 25, 42, 114], [0, 94, 100, 168], [0, 14, 38, 129]]
BASE6 = [[0, 1, 42, 59, 125, 135], [0, 25, 27, 48, 117, 145], [0, 19, 22, 31, 35, 74], [0, 8, 95, 110, 155, 175],
         [0, 49, 67, 99, 152, 176], [0, 30, 68, 130, 141, 174]]
VCODE = [5, 10, 20, 15, 1, 2, 4, 3, 6, 12, 24, 18, 7, 14, 23, 16, 8, 11, 22, 19, 9, 13, 21, 17]
VDEC = [24, 4, 5, 7, 6, 0, 8, 12, 16, 20, 1, 17, 9, 21, 13, 3, 15, 23, 11, 19, 2, 22, 18, 14, 10]
VADD = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 1, 2, 3, 4, 0, 6,
        7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 2, 3, 4, 0, 1, 7, 8, 9, 5, 6, 12,
        13, 14, 10, 11, 17, 18, 19, 15, 16, 22, 23, 24, 20, 21, 3, 4, 0, 1, 2, 8, 9, 5, 6, 7, 13, 14, 10, 11, 12,
        18, 19, 15, 16, 17, 23, 24, 20, 21, 22, 4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17,
        18, 24, 20, 21, 22, 23, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 0, 1, 2,
        3, 4, 6, 7, 8, 9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 1, 2, 3, 4, 0, 7, 8, 9, 5,
        6, 12, 13, 14, 10, 11, 17, 18, 19, 15, 16, 22, 23, 24, 20, 21, 2, 3, 4, 0, 1, 8, 9, 5, 6, 7, 13, 14, 10, 11,
        12, 18, 19, 15, 16, 17, 23, 24, 20, 21, 22, 3, 4, 0, 1, 2, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16,
        17, 18, 24, 20, 21, 22, 23, 4, 0, 1, 2, 3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 0, 1,
        2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 1, 2, 3, 4, 0, 6, 7, 8,
        9, 5, 12, 13, 14, 10, 11, 17, 18, 19, 15, 16, 22, 23, 24, 20, 21, 2, 3, 4, 0, 1, 7, 8, 9, 5, 6, 13, 14, 10,
        11, 12, 18, 19, 15, 16, 17, 23, 24, 20, 21, 22, 3, 4, 0, 1, 2, 8, 9, 5, 6, 7, 14, 10, 11, 12, 13, 19, 15,
        16, 17, 18, 24, 20, 21, 22, 23, 4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 0, 1,
        2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 15, 21, 22, 23, 24, 20, 1, 2, 3, 4, 0, 6, 7, 8,
        9, 5, 11, 12, 13, 14, 10, 17, 18, 19, 15, 16, 22, 23, 24, 20, 21, 2, 3, 4, 0, 1, 7, 8, 9, 5, 6, 12, 13, 14,
        10, 11, 18, 19, 15, 16, 17, 23, 24, 20, 21, 22, 3, 4, 0, 1, 2, 8, 9, 5, 6, 7, 13, 14, 10, 11, 12, 19, 15,
        16, 17, 18, 24, 20, 21, 22, 23, 4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 20, 21, 22, 23, 24, 0, 1,
        2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 20, 1, 2, 3, 4, 0, 6, 7, 8,
        9, 5, 11, 12, 13, 14, 10, 16, 17, 18, 19, 15, 22, 23, 24, 20, 21, 2, 3, 4, 0, 1, 7, 8, 9, 5, 6, 12, 13, 14,
        10, 11, 17, 18, 19, 15, 16, 23, 24, 20, 21, 22, 3, 4, 0, 1, 2, 8, 9, 5, 6, 7, 13, 14, 10, 11, 12, 18, 19,
        15, 16, 17, 24, 20, 21, 22, 23, 4, 0, 1, 2, 3, 9, 5, 6, 7, 8, 14, 10, 11, 12, 13, 19, 15, 16, 17, 18]
BETA = [1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 2, 3, 0, 2, 3, 0, 2, 3, 0, 2, 3, 0, 2, 3, 0, 2, 3, 0, 2, 3,
        0, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
BETA_INV = [0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1,
            2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1,
            0, 2, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 1, 2, 0]
IOTA = [1, 2, 3, 4, 5, 0, 2, 4, 3, 5, 0, 1, 4, 5, 3, 0, 2, 5, 1, 4, 0, 3, 1, 2, 5, 0, 1, 3, 2, 4, 1, 3, 5, 2, 4, 0,
        3, 2, 5, 4, 0, 4, 3, 1, 5, 0, 1, 2, 4, 5, 0, 1, 5, 3, 2, 0, 2, 1, 4, 3, 1, 2, 3, 4, 5, 0, 2, 4, 3, 5, 0, 1,
        4, 5, 3, 0, 2, 5, 1, 4, 0, 3, 1, 2, 5, 0, 1, 3, 2, 4, 1, 3, 5, 2, 4, 0, 3, 2, 5, 4, 0, 4, 3, 1, 5, 0, 1, 2,
        4, 5, 0, 1, 5, 3, 2, 0, 2, 1, 4, 3]
IOTA_INV = [0, 0, 1, 2, 3, 4, 0, 0, 1, 3, 2, 4, 0, 1, 0, 4, 2, 3, 0, 3, 1, 0, 4, 2, 0, 2, 3, 1, 0, 4, 0, 1, 3, 2, 4,
            0, 0, 0, 3, 1, 4, 2, 0, 0, 2, 1, 4, 3, 0, 3, 0, 2, 1, 4, 0, 1, 2, 0, 3, 4, 0, 1, 4, 3, 0, 2, 0, 2, 1, 4,
            3, 0, 0, 0, 1, 2, 3, 4, 0, 0, 1, 3, 2, 4, 0, 1, 0, 4, 2, 3, 0, 3, 1, 0, 4, 2, 0, 2, 3, 1, 0, 4, 0, 1, 3,
            2, 4, 0, 0, 0, 3, 1, 4, 2, 0, 0, 2, 1, 4, 3, 0, 3, 0, 2, 1, 4, 0, 1, 2, 0, 3, 4, 0, 1, 4, 3, 0, 2, 0, 2,
            1, 4, 3, 0]
MU = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 0, 1, 3, 2, 0, 0, 1, 3, 2, 0, 2, 3, 1, 0, 0, 2,
      3, 1, 0, 0, 2, 3, 1, 0, 0, 2, 3, 1, 0, 0, 2, 3, 1, 0, 0, 2, 3, 1, 0, 0, 2, 3, 1, 0, 0, 2, 3, 1, 0, 0, 2, 3, 1,
      0, 0, 0, 1, 3, 2, 0, 0, 1, 3, 2, 0, 0, 1, 3, 2, 3, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 3, 3, 3, 1, 0, 1, 3, 2, 1,
      2, 1, 3, 0, 1, 0, 3, 3, 2, 1, 0, 1, 3, 2, 1, 2, 1, 3, 2, 1, 0, 3, 3, 2, 3, 0, 1, 1, 2, 3, 0, 1, 3, 2, 3, 0, 3,
      3, 2, 1, 0, 1, 1, 2, 1, 0, 1, 3, 0, 1, 0, 1, 3, 2, 1, 0, 1, 1, 2, 1, 2, 1, 3, 0, 1, 0, 1, 3, 2, 0, 0, 0, 2, 0,
      0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 2, 0, 2, 1, 3, 2, 0, 0, 3, 3, 2, 2, 0, 1, 3, 2, 2, 0, 1, 3, 0, 2, 0,
      3, 3, 2, 2, 0, 1, 3, 2, 2, 2, 1, 3, 0, 2, 0, 1, 3, 2, 2, 0, 1, 1, 2, 2, 2, 1, 3, 2, 2, 0, 1, 3, 2, 0, 0, 1, 1,
      2, 0, 0, 1, 3, 0, 0, 0, 3, 3, 2, 3, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 3, 3, 3, 1, 0, 1, 3, 2, 1, 2, 1, 3, 0, 1,
      0, 3, 3, 2, 1, 0, 1, 3, 2, 1, 2, 1, 3, 2, 1, 0, 3, 3, 2, 3, 0, 1, 1, 2, 3, 0, 1, 3, 2, 3, 0, 3, 3, 2, 1, 0, 1,
      1, 2, 1, 0, 1, 3, 0, 1, 0, 1, 3, 2, 1, 0, 1, 1, 2, 1, 2, 1, 3, 0, 1, 0, 1, 3, 2]
PW3 = [1, 2, 1, 2]
PW5 = [1, 2, 4, 3]
PW15 = [1, 2, 4, 8]
IPW3 = [1, 2, 1, 2]
IPW5 = [1, 3, 4, 2]
INV2 = [1, 8, 4, 2]
CRT = [0, 6, 12, 3, 9, 10, 1, 7, 13, 4, 5, 11, 2, 8, 14]


def developed(base):
    lines = {}
    for block in base:
        for s in range(181):
            line = sorted((z + s) % 181 for z in block)
            for u in line:
                for v in line:
                    if u != v:
                        lines[u, v] = line
    return lines


def loop():
    four, six = developed(BASE4), developed(BASE6)
    log2, power2 = [0, 0, 1, 3, 2], [1, 2, 4, 3]

    def hull(i, m, j, n):
        return VDEC[VADD[VCODE[4 * i + m] * 25 + VCODE[4 * j + n]]]

    def template(a, i, m, b, j, n):
        s = 6 * a + i
        w = CRT[(IPW3[m] * BETA_INV[4 * s + b]) % 3 * 5 + (IPW5[m] * IOTA_INV[6 * s + j]) % 5]
        k = (n + 4 - MU[15 * s + PW15[m] * w % 15]) % 4
        w = (w + INV2[k]) % 15
        return ((BETA[3 * s + PW3[m] * (w % 3) % 3] * 6 + IOTA[5 * s + PW5[m] * (w % 5) % 5]) * 4
                + (MU[15 * s + PW15[m] * w % 15] + k) % 4)

    across = {(a, i, m, b, j, n): template(a, i, m, b, j, n) for a in range(4) for b in range(4) if a != b
              for i in range(6) for j in range(6) if i != j for m in range(4) for n in range(4)}

    def add(x, y):
        if x == 0 or y == 0:
            return x or y
        t, u = x - 1, y - 1
        m, i, p = t % 4, t // 4 % 6, t // 24
        n, j, q = u % 4, u // 4 % 6, u // 24
        if p == q and i == j:
            c = (power2[m] + power2[n]) % 5
            return 1 + (6 * p + i) * 4 + log2[c] if c else 0
        if p == q:
            r = hull(i, m, j, n)
            return 1 + (6 * p + r // 4) * 4 + r % 4
        if i == j:
            line = six[p, q]
            r = hull(line.index(p), m, line.index(q), n)
            return 1 + (6 * line[r // 4] + i) * 4 + r % 4
        line = four[p, q]
        r = across[line.index(p), i, m, line.index(q), j, n]
        return 1 + (6 * line[r // 24] + r // 4 % 6) * 4 + r % 4

    def cube(x):
        return 1 + (x - 1) // 4 * 4 + ((x - 1) % 4 + 3) % 4 if x else 0
    return [[add(cube(x), y) for y in range(4345)] for x in range(4345)]


# --- Size 337 = 7 * 48 + 1: on 0 and the pairs (a, v) with a in Z_7 and v in F_2^4 x Z_3. A fibre with 0 is a copy of
# Z_7 x Z_7 with x*y = 4(x + y); between fibres, (a, u)*(b, v) = (4(a + b), A_d u + A_-d v + c_d) with d = b - a, the
# matrices A_d acting on F_2^4 (their columns are the hexadecimal digits, the lowest first) and as 1 on Z_3. ---
MATRICES = {1: 0x1248, 2: 0x316F, 3: 0xCF28, 4: 0x4CE7, 5: 0xB826, 6: 0x9C2A}
SHIFTS = {1: 1, 2: 1, 3: 3, 4: 6, 5: 15, 6: 6}


def fibred():
    def apply(matrix, v):
        r = 0
        for j in range(4):
            if v >> j & 1:
                r ^= matrix >> 4 * j & 15
        return r

    def product(x, y):
        a, b = (x - 1) // 48, (y - 1) // 48
        if x == 0 or y == 0 or a == b:
            u, v = (x - 1) % 48 + 1 if x else 0, (y - 1) % 48 + 1 if y else 0
            w = 7 * (4 * (u // 7 + v // 7) % 7) + 4 * (u % 7 + v % 7) % 7
            return 48 * (a if x else b) + w if w else 0
        d, u, v = (b - a) % 7, (x - 1) % 48, (y - 1) % 48
        return (1 + 48 * (4 * (a + b) % 7) + 16 * ((u // 16 + v // 16) % 3)
                + (apply(MATRICES[d], u % 16) ^ apply(MATRICES[7 - d], v % 16) ^ SHIFTS[d]))
    return [[product(x, y) for y in range(337)] for x in range(337)]


# --- The check ---
SATISFIED = {
    337: [1, 3, 8, 23, 47, 75, 99, 118, 151, 203, 222, 255, 274, 307, 326, 359, 375],
    1345: [1, 3, 8, 23, 47, 75, 99, 151, 203, 255, 261, 307, 326, 359, 375],
    4345: [1, 99, 105, 151, 167],
    4801: [1, 3, 8, 23, 47, 75, 99, 151, 167, 203, 209, 255, 307, 326, 359, 375],
    5209: [1, 3, 8, 23, 47, 75, 99, 151, 203, 209, 255, 264, 307, 326, 359, 375],
}


def compiled(law):
    """The law as a function of a table T and values of its variables, true where its sides agree."""
    def side(text):
        tokens = re.findall(r"[a-z]|[()]", text)

        def term(k):
            parts = []
            while k < len(tokens) and tokens[k] != ")":
                if tokens[k] == "(":
                    inner, k = term(k + 1)
                    parts.append(inner)
                else:
                    parts.append(tokens[k])
                k += 1
            assert len(parts) in (1, 2)
            return (parts[0] if len(parts) == 1 else f"T[{parts[0]}][{parts[1]}]"), k
        return term(0)[0]
    lhs, rhs = law.split(" = ")
    variables = sorted(set(re.findall("[a-z]", law)))
    body = f"{side(lhs)} == {side(rhs)}"
    return variables, eval(f"lambda T, {', '.join(variables)}: {body}"), body


def check(size, laws):
    table = {337: fibred, 1345: glued, 4345: loop}.get(size, lambda: cyclotomic(size))()
    assert all(len(row) == size and all(0 <= v < size for v in row) for row in table)
    rng = random.Random(0)
    for number, law in laws.items():
        variables, holds, body = compiled(law)
        if number in SATISFIED[size]:
            assert set(variables) <= {"x", "y"}, law
            every = eval(f"lambda T, R: all({body} for x in R" + (" for y in R)" if "y" in variables else ")"))
            assert every(table, range(size)), f"E{number} fails"
        else:
            assert any(not holds(table, *(rng.randrange(size) for _ in variables)) for _ in range(100000)), f"E{number}?"
    print(f"size {size}: satisfies {', '.join(f'E{n}' for n in SATISFIED[size])}; violates the other "
          f"{len(laws) - len(SATISFIED[size])} laws", flush=True)


if __name__ == "__main__":
    LAWS = {int(n): law for n, law in re.findall(r"^E?(\d+): (.*)$", open(sys.argv[1], encoding="utf-8").read(), re.M)}
    for SIZE in [int(s) for s in sys.argv[2:]] or sorted(SATISFIED):
        check(SIZE, LAWS)
