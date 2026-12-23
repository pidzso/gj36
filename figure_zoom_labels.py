# figure_zoom_labels.py: the labelled points of Figure 5 (the boxes A, B, C, D of Figure 4, magnified).
# Reads the witness points printed by face_witnesses.py (data/face_witnesses.txt) and prints, for each box, the
# TikZ commands that place a dot with its label at the witness point of every face whose witness lies in the box.
# Floating point, for drawing only.  Usage: python figure_zoom_labels.py     (under 1 s)
import re
W={}
for line in open('data/face_witnesses.txt'):
    m=re.match(r'(\d{5})\s+witness .*~ \(([-\d.]+), ([-\d.]+)\)',line)
    if m: W[m.group(1)]=(float(m.group(2)),float(m.group(3)))
wins={'A':(-0.300,-0.150,0.025),'B':(-0.205,-0.085,0.03),'C':(-0.065,0.08,0.035),'D':(-0.755,0.758,0.02)}
for k,(cx,cy,h) in wins.items():
    print('%',k)
    for lab,(x,y) in sorted(W.items()):
        if abs(x-cx)<h and abs(y-cy)<h: print('\\lab{%.6f}{%.6f}{%s}'%(x,y,lab))
