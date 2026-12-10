import markdown
src=open('PAPER.md',encoding='utf-8').read()
html=markdown.markdown(src, extensions=['tables'])
css="""body{font-family:Georgia,'Times New Roman',serif;max-width:820px;margin:40px auto;padding:0 24px;line-height:1.55;color:#111}
h1{font-size:1.9em;margin-bottom:.1em} h2{font-size:1.35em;border-bottom:1px solid #ccc;padding-bottom:.2em;margin-top:1.6em} h3{font-size:1.1em}
table{border-collapse:collapse;margin:1em 0;font-size:.92em} td,th{border:1px solid #bbb;padding:4px 9px} th{background:#f3f3f3}
code{font-family:Consolas,monospace;font-size:.9em;background:#f5f5f5;padding:0 3px} hr{border:none;border-top:1px solid #ddd}
@media print{body{margin:0;max-width:none} h2{page-break-after:avoid} table{page-break-inside:avoid}}"""
open('PAPER.html','w',encoding='utf-8').write(f'<!DOCTYPE html><html><head><meta charset="utf-8"><title>The arithmetic of depth in Egyptian-fraction problems</title><style>{css}</style></head><body>{html}</body></html>')
print('html ok')
