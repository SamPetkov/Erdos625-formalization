"""Run 'python make_motion.py' with Pillow to rebuild motion.gif."""

from itertools import combinations
from math import cos, pi, sin
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

SIZE = (840, 420)
S = 2
NAVY, WHITE, MUTED = "#0B192B", "#F5F1E6", "#B6CBDD"
TEAL, GOLD, CORAL, BLUE = "#4FE0CD", "#FFC85B", "#FF856E", "#A9A3FF"
EDGES = list(combinations(range(4), 2)) + [((i+1) % 4, i+4) for i in range(4)]
ORDINARY = [(i, i+4) for i in range(4)]
MIXED = [tuple(range(4)), tuple(range(4, 8))]
COLORS = (TEAL, GOLD, CORAL, BLUE)


def check():
    def edges(part):
        return sum(a in part and b in part for a, b in EDGES)

    for partition in (ORDINARY, MIXED):
        assert sorted(v for part in partition for v in part) == list(range(8))
    assert all(edges(pair) == 0 for pair in ORDINARY)
    assert edges(MIXED[0]) == 6 and edges(MIXED[1]) == 0
    # The clique forces four ordinary colors. The whole graph is neither
    # complete nor empty, so a single group cannot be a cocoloring.
    assert 0 < len(EDGES) < 28


def font(size, bold=False):
    for name in (("segoeuib.ttf", "DejaVuSans-Bold.ttf") if bold else
                 ("segoeui.ttf", "DejaVuSans.ttf")):
        try:
            return ImageFont.truetype(name, size*S)
        except OSError:
            pass
    return ImageFont.load_default(size*S)


TITLE, BODY, LETTER, DETAIL = font(24, True), font(18), font(18, True), font(16, True)


def mix(first, last, t):
    def rgb(value):
        if isinstance(value, tuple):
            return value
        return tuple(int(value[i:i+2], 16) for i in (1, 3, 5))
    return tuple(round(a+(b-a)*t) for a, b in zip(rgb(first), rgb(last)))


def frame(t):
    im = Image.new("RGB", (SIZE[0]*S, SIZE[1]*S), NAVY)
    d = ImageDraw.Draw(im)

    def label(x, y, msg, f, ink, anchor="lm"):
        d.text((x*S, y*S), msg, font=f, fill=ink, anchor=anchor)

    def dot(x, y, r, ink):
        d.ellipse(((x-r)*S, (y-r)*S, (x+r)*S, (y+r)*S), ink)

    def line(p, q, ink, width):
        d.line(tuple(c*S for c in (*p, *q)), ink, int(width*S))

    def panel(top, name, rule, partition, strength):
        label(457, top, name, TITLE, mix("#7791AA", WHITE, strength))
        label(457, top+37, rule, BODY, mix("#7992A9", MUTED, strength))
        x = 457
        for i, group in enumerate(partition):
            col = mix("#8297AC", COLORS[i], strength)
            w = len(group)*36
            d.rounded_rectangle((x*S, (top+70)*S, (x+w)*S, (top+111)*S),
                                radius=19*S, fill=mix(NAVY, col, .14),
                                outline=col, width=S)
            for k, v in enumerate(group):
                label(x+18+k*36, top+90, chr(65+v), LETTER, col, "mm")
            x += w+12

    line((418, 36), (418, 384), "#304760", 1)
    panel(53, "Ordinary coloring", "No edges inside any group.", ORDINARY, 1-t)
    panel(248, "Cocoloring", "All edges or none inside each group.", MIXED, t)
    for y, msg, color, strength in [(53, "4 groups", TEAL, 1-t), (248, "2 groups", GOLD, t)]:
        label(795, y, msg, DETAIL, mix("#8297AC", color, strength), "rm")
    dot(418, 108+195*t, 11, NAVY)
    dot(418, 108+195*t, 6, mix(TEAL, GOLD, t))

    # Inner vertices stay a clique. Each outer vertex is adjacent to the
    # next inner vertex clockwise and can share its radial partner's color.
    cx, cy = 208, 210
    points = []
    for r, twist in [(91-12*t, -.12), (174+5*t, .09)]:
        for i in range(4):
            angle = pi*(-.75+i/2) + twist*sin(pi*t)
            points.append((cx+r*cos(angle), cy+r*sin(angle)))

    # Region shading shows how the four pairs regroup into a ring and a core.
    strength = max(0, 2*t-1)
    for r, ink in [(155, mix(NAVY, GOLD, .14*strength)), (97, NAVY),
                   (85, mix(NAVY, TEAL, .18*strength))]:
        d.rounded_rectangle(((cx-r)*S, (cy-r)*S, (cx+r)*S, (cy+r)*S),
                            radius=35*S, fill=ink)
    if t < .5:
        for i in range(4):
            p, q = points[i], points[i+4]
            ink = mix(NAVY, COLORS[i], .20*(1-2*t))
            line(p, q, ink, 58)
            dot(*p, 29, ink)
            dot(*q, 29, ink)
    for a, b in EDGES:
        ink = mix("#9BAFC3", TEAL, t) if b < 4 else "#839BB0"
        line(points[a], points[b], ink, 3 if b < 4 else 2)
    for i, (x, y) in enumerate(points):
        color = mix(COLORS[i % 4], TEAL if i < 4 else GOLD, t)
        dot(x, y, 22, NAVY)
        dot(x, y, 18, color)
        label(x, y-1, chr(65+i), LETTER, NAVY, "mm")
    return im.resize(SIZE, Image.Resampling.LANCZOS)


def main():
    check()
    images = [frame((1-cos(pi*i/32))/2) for i in range(33)]
    sample = Image.new("RGB", (840, 420*4))
    for j in range(16):
        tile = images[round(j*32/15)].resize((420, 210), Image.Resampling.NEAREST)
        sample.paste(tile, (420*(j % 2), 210*(j // 2)))
    palette = sample.quantize(colors=256)
    frames = [img.quantize(palette=palette, dither=Image.Dither.NONE) for img in images]
    frames.extend(frames[-2:0:-1])
    durations = [2300 if i in (0, 32) else 50 for i in range(len(frames))]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=durations, loop=0, disposal=1)


if __name__ == "__main__":
    main()
